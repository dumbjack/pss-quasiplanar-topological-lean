module

public import PSS.Topology.AffineTriangleChart

@[expose] public section
open unitInterval
noncomputable section
namespace PSS.Topology

theorem closedSegment_eq_segment (x y : Point) :
    closedSegment x y = segment ℝ x y := by
  rw [segment_eq_image]
  rfl

def segmentPath (x y : Point) : Path x y where
  toContinuousMap := ⟨fun t => segmentPoint x y t.val,by unfold segmentPoint; fun_prop⟩
  source' := by change segmentPoint x y 0 = _; simp [segmentPoint]
  target' := by change segmentPoint x y 1 = _; simp [segmentPoint]

theorem segmentPath_range (x y : Point) :
    Set.range (segmentPath x y) = closedSegment x y := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t.val,t.property,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t,ht⟩,rfl⟩

/-- A finite polygonal walk, with each entire segment contained in S.
Repeated vertices and self-intersection are allowed at this stage. -/
inductive PolygonalIn (S : Set Point) : Point → Point → ℕ → Prop
  | refl (x : Point) (hx : x ∈ S) : PolygonalIn S x x 0
  | step {x y z : Point} {n : ℕ} (h : PolygonalIn S x y n)
      (hs : closedSegment y z ⊆ S) : PolygonalIn S x z (n+1)

theorem PolygonalIn.joinedIn {S : Set Point} {x y : Point} {n : ℕ}
    (h : PolygonalIn S x y n) : JoinedIn S x y := by
  induction h with
  | refl hx =>
    exact ⟨Path.refl _,fun t => hx⟩
  | step h hs ih =>
    apply ih.trans
    refine ⟨segmentPath _ _,fun t => hs ?_⟩
    rw [← segmentPath_range]
    exact Set.mem_range_self t

/-- A compact path can be approximated by a finite polygonal walk
contained in any prescribed positive-radius tube of its trace. -/
theorem exists_polygonal_walk_in_tube (f : ℝ → Point) (hf : Continuous f)
    (r : ℝ) (hr : 0 < r) :
    ∃ n : ℕ, PolygonalIn (Metric.thickening r (f '' Set.Icc (0:ℝ) 1)) (f 0) (f 1) n := by
  let S := Metric.thickening r (f '' Set.Icc (0:ℝ) 1)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (0:ℝ) 1) hf.continuousOn
  obtain ⟨δ,hδ,hcont⟩ := Metric.uniformContinuousOn_iff.mp huc r hr
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  have hNpos : 0 < (N:ℝ) := (one_div_pos.mpr hδ).trans hN
  have hsmall : 1/(N:ℝ) < δ := (one_div_lt hNpos hδ).mpr hN
  let q : ℕ → ℝ := fun j => (j:ℝ)/(N:ℝ)
  have hq (j : ℕ) (hj : j ≤ N) : q j ∈ Set.Icc (0:ℝ) 1 := by
    exact ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le,
      (div_le_iff₀ hNpos).mpr (by simpa using (Nat.cast_le.mpr hj : (j:ℝ) ≤ (N:ℝ)))⟩
  have hq0 : q 0 = 0 := by simp [q]
  have hqN : q N = 1 := by simp [q,hNpos.ne']
  have hstep (j : ℕ) (hj : j+1 ≤ N) :
      closedSegment (f (q j)) (f (q (j+1))) ⊆ S := by
    have hj' : j ≤ N := by omega
    have hdist : dist (q (j+1)) (q j) < δ := by
      rw [Real.dist_eq]
      have he : q (j+1) - q j = 1/(N:ℝ) := by
        dsimp [q]; rw [Nat.cast_add,Nat.cast_one]; ring
      rw [he,abs_of_pos (one_div_pos.mpr hNpos)]
      exact hsmall
    have hnear := hcont (q (j+1)) (hq _ hj) (q j) (hq _ hj') hdist
    have hcenter : f (q j) ∈ f '' Set.Icc (0:ℝ) 1 := ⟨q j,hq j hj',rfl⟩
    have hball : Metric.ball (f (q j)) r ⊆ S := by
      intro z hz
      exact Metric.mem_thickening_iff.mpr ⟨_,hcenter,Metric.mem_ball.mp hz⟩
    rw [closedSegment_eq_segment]
    exact ((convex_ball (f (q j)) r).segment_subset
      (Metric.mem_ball_self hr) (Metric.mem_ball.mpr hnear)).trans hball
  have hwalk : ∀ j ≤ N, PolygonalIn S (f 0) (f (q j)) j := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [hq0]
      apply PolygonalIn.refl
      exact Metric.mem_thickening_iff.mpr ⟨f 0,⟨0,by norm_num,rfl⟩,by simpa using hr⟩
    | succ j ih =>
      intro hj
      exact PolygonalIn.step (ih (by omega)) (hstep j hj)
  exact ⟨N,by simpa only [hqN] using hwalk N le_rfl⟩

/-- A continuous compact path avoiding a closed obstruction can be
replaced by a polygonal walk avoiding the same obstruction. -/
theorem exists_polygonal_walk_avoiding_closed (f : ℝ → Point) (hf : Continuous f)
    (B : Set Point) (hB : IsClosed B)
    (hdis : Disjoint (f '' Set.Icc (0:ℝ) 1) B) :
    ∃ n : ℕ, PolygonalIn Bᶜ (f 0) (f 1) n := by
  obtain ⟨r,hr,hclear⟩ := compact_clearance_tube (isCompact_Icc.image hf) hB hdis
  obtain ⟨n,hw⟩ := exists_polygonal_walk_in_tube f hf r hr
  have hmono : ∀ {x y : Point} {n : ℕ}, PolygonalIn (Metric.thickening r
      (f '' Set.Icc (0:ℝ) 1)) x y n → PolygonalIn Bᶜ x y n := by
    intro x y n hh
    induction hh with
    | refl hx => exact .refl _ ((Set.disjoint_left.mp hclear) hx)
    | step h hs ih => exact .step ih (fun _ hz => (Set.disjoint_left.mp hclear) (hs hz))
  exact ⟨n,hmono hw⟩

end PSS.Topology
