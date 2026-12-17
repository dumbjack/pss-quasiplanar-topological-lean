module

public import PSS.Topology.MeshAngularNeighbor

@[expose] public section

noncomputable section
namespace PSS.Topology

/-- Any ray with strictly intermediate angular direction enters the
open triangle near its origin, regardless of its endpoint distance. -/
theorem segment_enters_wedge_of_det {A B C Q : Point}
    (hd : 0 < triangleDet A B C)
    (hQ : 0 < triangleDet A B Q) (hCQ : triangleDet A C Q < 0) :
    ∃ z ∈ closedSegment A Q, z ∈ openTriangle A B C := by
  let φ := triangleChart A B C hd.ne'
  have hcoords := triangleDet_chart_coordinates A B C Q hd.ne'
  have hx : 0 < (φ Q).1 := by
    change 0 < (triangleChart A B C hd.ne' Q).1
    rw [hcoords.1,triangleDet_swap C A]
    exact div_pos (neg_pos.mpr hCQ) hd
  have hy : 0 < (φ Q).2 := by
    change 0 < (triangleChart A B C hd.ne' Q).2
    rw [hcoords.2.1]
    exact div_pos hQ hd
  let w := (φ Q).1+(φ Q).2
  have hw : 0 < w := add_pos hx hy
  let t := min 1 (1/w)/2
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by
    have h := min_le_left (1:ℝ) (1/w)
    dsimp [t] at ht ⊢
    linarith
  have htW : t*w < 1 := by
    have h := min_le_right (1:ℝ) (1/w)
    have h' : t < 1/w := by dsimp [t] at ht ⊢; linarith
    exact (lt_div_iff₀ hw).mp h'
  refine ⟨segmentPoint A Q t,⟨t,⟨ht.le,ht1⟩,rfl⟩,?_⟩
  apply (mem_openTriangle_iff_chart A B C _ hd.ne').mpr
  rw [triangleChart_segmentPoint,triangleChart_A]
  simp only [segmentPoint,mul_zero,zero_add]
  change 0 < t*(φ Q).1 ∧ 0 < t*(φ Q).2 ∧ t*(φ Q).1+t*(φ Q).2 < 1
  refine ⟨mul_pos ht hx,mul_pos ht hy,?_⟩
  dsimp [w] at htW
  linarith [mul_add t (φ Q).1 (φ Q).2]

theorem closedTriangle_subset_convex {A B C : Point}
    (hd : triangleDet A B C ≠ 0) {S : Set Point} (hS : Convex ℝ S)
    (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S) :
    closedTriangle A B C hd ⊆ S := by
  let φ := triangleChart A B C hd
  intro z hz
  let x := (φ z).1
  let y := (φ z).2
  have hx : 0 ≤ x := hz.1
  have hy : 0 ≤ y := hz.2.1
  have hxy : x+y ≤ 1 := hz.2.2
  by_cases he : x+y = 0
  · have hx0 : x=0 := by linarith
    have hy0 : y=0 := by linarith
    have he' : φ z = φ A := by
      rw [show φ A = (0,0) from triangleChart_A _ _ _ _]
      exact Prod.ext hx0 hy0
    exact (φ.injective he').symm ▸ hA
  have hp : 0 < x+y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm he)
  have hq : y/(x+y) ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hy hp.le,
    (div_le_iff₀ hp).mpr (by linarith)⟩
  let b := segmentPoint B C (y/(x+y))
  have hb : b ∈ S := by
    apply hS.segment_subset hB hC
    rw [← closedSegment_eq_segment]
    exact ⟨_,hq,rfl⟩
  have hz' : z = segmentPoint A b (x+y) := by
    apply φ.injective
    change φ z = φ (segmentPoint A b (x+y))
    dsimp [b,φ]
    rw [triangleChart_segmentPoint,triangleChart_segmentPoint,triangleChart_A,
      triangleChart_B,triangleChart_C]
    apply Prod.ext <;> change _ = _ <;> simp only [segmentPoint,mul_zero,mul_one,zero_add,add_zero] <;>
      change _ = _ <;> first
      | (change x = _; field_simp [hp.ne'] <;> ring)
      | (change y = _; field_simp [hp.ne'] <;> ring)
  rw [hz']
  apply hS.segment_subset hA hb
  rw [← closedSegment_eq_segment]
  exact ⟨_,⟨hp.le,hxy⟩,rfl⟩

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)

/-- Two empty selected triangles on the same side of a common selected
edge cannot have different third corners. -/
theorem left_empty_triangle_unique (M : Set (Set Point))
    (i j k l : Corner (V := V))
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hk : 0 < triangleDet (T.corner i) (T.corner j) (T.corner k))
    (hl : 0 < triangleDet (T.corner i) (T.corner j) (T.corner l))
    (hAC : closedSegment (T.corner i) (T.corner k) ∈ M)
    (hAD : closedSegment (T.corner i) (T.corner l) ∈ M)
    (hnoK : ∀ s ∈ M, Disjoint s (openTriangle (T.corner i) (T.corner j) (T.corner k)))
    (hnoL : ∀ s ∈ M, Disjoint s (openTriangle (T.corner i) (T.corner j) (T.corner l))) :
    k = l := by
  by_contra hkl
  have hne := T.triples_generic i k l hik hkl hil
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨z,hz,ho⟩ := segment_enters_wedge_of_det hk hl h
    exact (Set.disjoint_left.mp (hnoK _ hAD)) hz ho
  · have h' : triangleDet (T.corner i) (T.corner l) (T.corner k) < 0 := by
      rw [triangleDet_swap_last]
      linarith
    obtain ⟨z,hz,ho⟩ := segment_enters_wedge_of_det hl hk h'
    exact (Set.disjoint_left.mp (hnoL _ hAC)) hz ho

/-- Closed corner triangles all stay inside the outer triangle. -/
theorem corner_triangle_subset_outer (i j k : Corner (V := V))
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    closedTriangle (T.corner i) (T.corner j) (T.corner k)
      (T.triples_generic i j k hij hjk hik) ⊆ T.triangleClosed none :=
  closedTriangle_subset_convex (T.triples_generic i j k hij hjk hik)
    (closedTriangle_convex _ _ _ (T.positive none).ne')
    (T.corner_mem_meshRegion i).1 (T.corner_mem_meshRegion j).1
    (T.corner_mem_meshRegion k).1

/-- An empty triangular cycle cannot enter a hole if it has a corner
outside that hole. A segment to the outside corner would meet a
selected hole-boundary side strictly within the empty triangle. -/
theorem empty_triangle_avoids_hole (M : Set (Set Point))
    (hB : T.boundarySegments ⊆ M)
    (i j k : Corner (V := V))
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hno : ∀ s ∈ M, Disjoint s (openTriangle (T.corner i) (T.corner j) (T.corner k)))
    (v : V) (q : Corner (V := V))
    (hq : q=i ∨ q=j ∨ q=k) (hqout : q.1 ≠ some v) :
    Disjoint (openTriangle (T.corner i) (T.corner j) (T.corner k)) (T.triangleOpen (some v)) := by
  let hd := T.triples_generic i j k hij hjk hik
  have hqC : T.corner q ∈ closedTriangle (T.corner i) (T.corner j) (T.corner k) hd := by
    rcases hq with h | h | h <;> subst q <;>
      first
      | exact (triangleBoundary_subset_closedTriangle _ _ _ hd) (Or.inl (Or.inl (closedSegment_left _ _)))
      | exact (triangleBoundary_subset_closedTriangle _ _ _ hd) (Or.inl (Or.inl (closedSegment_right _ _)))
      | exact (triangleBoundary_subset_closedTriangle _ _ _ hd) (Or.inl (Or.inr (closedSegment_right _ _)))
  have hq' : T.corner q ∉ T.triangleClosed (some v) :=
    fun h => hqout ((T.corner_mem_inner_closed_iff q v).mp h)
  apply Set.disjoint_left.mpr
  intro z hz hzo
  obtain ⟨t,ht,hbd,_,_⟩ := segment_unique_triangle_exit
    (T.A (some v)) (T.B (some v)) (T.H (some v)) z (T.corner q)
    (T.positive (some v)).ne' hzo hq'
  have hw := segmentPoint_mem_openTriangle (T.corner i) (T.corner j) (T.corner k) z
    (T.corner q) hd hz hqC t ht.1.le ht.2
  have hbd' : segmentPoint z (T.corner q) t ∈
      closedSegment (T.A (some v)) (T.B (some v)) ∪
      closedSegment (T.B (some v)) (T.H (some v)) ∪
      closedSegment (T.H (some v)) (T.A (some v)) :=
    (closedTriangle_diff_openTriangle _ _ _ (T.positive (some v)).ne') ▸ hbd
  rcases hbd' with (h | h) | h
  · exact (Set.disjoint_left.mp (hno _ (hB ⟨(some v,0),rfl⟩))) h hw
  · exact (Set.disjoint_left.mp (hno _ (hB ⟨(some v,1),rfl⟩))) h hw
  · exact (Set.disjoint_left.mp (hno _ (hB ⟨(some v,2),rfl⟩))) h hw

/-- A triangular cycle with empty interior is an actual mesh face
unless all three corners belong to one of the removed holes. -/
theorem empty_triangle_inside_mesh (M : Set (Set Point))
    (hB : T.boundarySegments ⊆ M)
    (i j k : Corner (V := V))
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hno : ∀ s ∈ M, Disjoint s (openTriangle (T.corner i) (T.corner j) (T.corner k)))
    (hnotHole : ∀ v : V, ¬ (i.1 = some v ∧ j.1 = some v ∧ k.1 = some v)) :
    openTriangle (T.corner i) (T.corner j) (T.corner k) ⊆ T.meshRegion := by
  intro z hz
  refine ⟨T.corner_triangle_subset_outer i j k hij hjk hik
    (openTriangle_subset_closedTriangle _ _ _ (T.triples_generic i j k hij hjk hik) hz),?_⟩
  intro hhole
  obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hhole
  have hq : ∃ q : Corner (V := V), (q=i ∨ q=j ∨ q=k) ∧ q.1 ≠ some v := by
    by_contra! hn
    exact hnotHole v ⟨hn i (Or.inl rfl),hn j (Or.inr (Or.inl rfl)),hn k (Or.inr (Or.inr rfl))⟩
  obtain ⟨q,hq,hqo⟩ := hq
  exact (Set.disjoint_left.mp (T.empty_triangle_avoids_hole M hB i j k hij hjk hik hno v q hq hqo)) hz hv

end GenericTriangleSystem
end PSS.Topology
