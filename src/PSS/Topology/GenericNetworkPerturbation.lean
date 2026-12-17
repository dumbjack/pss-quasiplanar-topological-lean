module

public import PSS.Topology.ActualMeshCuts

@[expose] public section
noncomputable section
namespace PSS.Topology

/-- Linear interpolation is uniformly stable in its two endpoints. -/
theorem dist_segmentPoint_le_max (a b a' b' : Point) (t : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (segmentPoint a' b' t) (segmentPoint a b t) ≤
      max (dist a' a) (dist b' b) := by
  let R := max (dist a' a) (dist b' b)
  have hA : dist a' a ≤ R := le_max_left _ _
  have hB : dist b' b ≤ R := le_max_right _ _
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le] at hA hB
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le]
  have h0 : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have h1 : 0 ≤ t := ht.1
  simp only [segmentPoint]
  constructor <;> constructor
  · have h := mul_le_mul_of_nonneg_left hA.1.1 h0
    have h' := mul_le_mul_of_nonneg_left hB.1.1 h1
    nlinarith
  · have h := mul_le_mul_of_nonneg_left hA.1.2 h0
    have h' := mul_le_mul_of_nonneg_left hB.1.2 h1
    nlinarith
  · have h := mul_le_mul_of_nonneg_left hA.2.1 h0
    have h' := mul_le_mul_of_nonneg_left hB.2.1 h1
    nlinarith
  · have h := mul_le_mul_of_nonneg_left hA.2.2 h0
    have h' := mul_le_mul_of_nonneg_left hB.2.2 h1
    nlinarith

/-- Nonintersection of compact straight segments is stable under
sufficiently small independent motions of all four endpoints. -/
theorem exists_segment_separation_radius (a b c d : Point)
    (hdis : Disjoint (closedSegment a b) (closedSegment c d)) :
    ∃ r > 0, ∀ a' b' c' d' : Point,
      dist a' a < r → dist b' b < r → dist c' c < r → dist d' d < r →
      Disjoint (closedSegment a' b') (closedSegment c' d') := by
  obtain ⟨ρ,hρ,hclear⟩ := compact_clearance_tube (closedSegment_compact a b)
    (closedSegment_compact c d).isClosed hdis
  refine ⟨ρ/2,by positivity,?_⟩
  intro a' b' c' d' ha hb hc hd
  apply Set.disjoint_left.mpr
  intro z hz hw
  obtain ⟨s,hs,he⟩ := hz
  obtain ⟨t,ht,hf⟩ := hw
  have h1 := (dist_segmentPoint_le_max a b a' b' s hs).trans_lt (max_lt ha hb)
  have h2 := (dist_segmentPoint_le_max c d c' d' t ht).trans_lt (max_lt hc hd)
  rw [he] at h1
  rw [hf] at h2
  have htri := dist_triangle (segmentPoint c d t) z (segmentPoint a b s)
  rw [dist_comm (segmentPoint c d t) z] at htri
  have hm : segmentPoint c d t ∈ Metric.thickening ρ (closedSegment a b) :=
    Metric.mem_thickening_iff.mpr ⟨segmentPoint a b s,⟨s,hs,rfl⟩,by linarith⟩
  exact (Set.disjoint_left.mp hclear) hm ⟨t,ht,rfl⟩

/-- Simultaneously preserve every disjoint pair of segments among a
finite indexed configuration, while placing all new points in general
position. The original positions need not be injective. -/
theorem exists_generic_segment_perturbation {I : Type*} [Fintype I]
    (p : I → Point) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : I → Point,
      (∀ i, dist (f i) (p i) < ε) ∧ Function.Injective f ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → triangleDet (f i) (f j) (f k) ≠ 0) ∧
      (∀ i j k l, Disjoint (closedSegment (p i) (p j)) (closedSegment (p k) (p l)) →
        Disjoint (closedSegment (f i) (f j)) (closedSegment (f k) (f l))) := by
  classical
  let Q := {q : I × I × I × I //
    Disjoint (closedSegment (p q.1) (p q.2.1)) (closedSegment (p q.2.2.1) (p q.2.2.2))}
  have h (q : Q) := exists_segment_separation_radius
    (p q.val.1) (p q.val.2.1) (p q.val.2.2.1) (p q.val.2.2.2) q.property
  choose r hr hsep using h
  let S : Set ℝ := insert ε (Set.range r)
  have hS : S.Finite := (Set.finite_range r).insert ε
  have hSnon : hS.toFinset.Nonempty := ⟨ε,hS.mem_toFinset.mpr (Or.inl rfl)⟩
  obtain ⟨δ,hδ,hmin⟩ := Finset.exists_min_image hS.toFinset id hSnon
  have hδpos : 0 < δ := by
    have hh := hS.mem_toFinset.mp hδ
    rcases hh with hh | hh
    · rw [hh]; exact hε
    · obtain ⟨q,rfl⟩ := hh
      exact hr q
  obtain ⟨f,hf,_,hinj,_,htrip,_⟩ := exists_generic_points_in_balls
    (∅ : Set Point) Set.finite_empty p (fun _ => δ) (fun _ => hδpos)
  have hδle (x : ℝ) (hx : x ∈ S) : δ ≤ x := hmin x (hS.mem_toFinset.mpr hx)
  refine ⟨f,fun i => (Metric.mem_ball.mp (hf i)).trans_le (hδle ε (Or.inl rfl)),hinj,htrip,?_⟩
  intro i j k l hdis
  let q : Q := ⟨(i,j,k,l),hdis⟩
  have hle := hδle (r q) (Or.inr ⟨q,rfl⟩)
  exact hsep q _ _ _ _ ((Metric.mem_ball.mp (hf i)).trans_le hle)
    ((Metric.mem_ball.mp (hf j)).trans_le hle)
    ((Metric.mem_ball.mp (hf k)).trans_le hle)
    ((Metric.mem_ball.mp (hf l)).trans_le hle)

end PSS.Topology
