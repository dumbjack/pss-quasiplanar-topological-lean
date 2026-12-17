module

public import PSS.Topology.MeshCoverageRay

@[expose] public section

noncomputable section
namespace PSS.Topology

theorem segmentPoint_backtrack (x y : Point) (t u : ℝ) :
    segmentPoint (segmentPoint x y t) x u = segmentPoint x y ((1-u)*t) := by
  apply Prod.ext <;> simp [segmentPoint] <;> ring

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)

theorem generic_hit_oriented_side (M : Set (Set Point))
    (hsub : M ⊆ T.candidateSegments) (x y : Point) (t : ℝ) (ht : 0 < t)
    (hgen : ∀ i : Corner (V := V), triangleDet x (T.corner i) y ≠ 0)
    (hM : segmentPoint x y t ∈ meshCuts M)
    (hn : segmentPoint x y t ∉ Set.range T.corner) :
    ∃ i j : Corner (V := V), i ≠ j ∧
      closedSegment (T.corner i) (T.corner j) ∈ M ∧
      segmentPoint x y t ∈ closedSegment (T.corner i) (T.corner j) ∧
      0 < triangleDet (T.corner i) (T.corner j) x := by
  obtain ⟨L,hL⟩ := Set.mem_iUnion.mp hM
  obtain ⟨⟨i,j,hij,he⟩,_⟩ := hsub L.property
  rw [he] at hL
  have hsel : closedSegment (T.corner i) (T.corner j) ∈ M := he ▸ L.property
  have hdet : triangleDet (T.corner i) (T.corner j) x ≠ 0 := by
    intro hh
    have hz := triangleDet_zero_of_mem_segment hL
    rw [triangleDet_segmentPoint_affine,hh,mul_zero,zero_add] at hz
    have hy := (mul_eq_zero.mp hz).resolve_left ht.ne'
    exact hgen i (det_collinear_trans (fun he => hij (T.corner_injective he)) hh hy)
  rcases lt_or_gt_of_ne hdet with h | h
  · refine ⟨j,i,hij.symm,by rwa [closedSegment_symm],by rwa [closedSegment_symm],?_⟩
    rw [triangleDet_swap]
    exact neg_pos.mpr h
  · exact ⟨i,j,hij,hsel,hL,h⟩

theorem selected_triangle_boundary_subset_meshCuts (M : Set (Set Point))
    (i j k : Corner (V := V))
    (hAB : closedSegment (T.corner i) (T.corner j) ∈ M)
    (hAC : closedSegment (T.corner i) (T.corner k) ∈ M)
    (hBC : closedSegment (T.corner j) (T.corner k) ∈ M) :
    closedSegment (T.corner i) (T.corner j) ∪
      closedSegment (T.corner j) (T.corner k) ∪
      closedSegment (T.corner k) (T.corner i) ⊆ meshCuts M := by
  rintro z ((h | h) | h)
  · exact Set.mem_iUnion.mpr ⟨⟨_,hAB⟩,h⟩
  · exact Set.mem_iUnion.mpr ⟨⟨_,hBC⟩,h⟩
  · have hh : z ∈ closedSegment (T.corner i) (T.corner k) := by rwa [closedSegment_symm]
    exact Set.mem_iUnion.mpr ⟨⟨_,hAC⟩,hh⟩

/-- If the first cut on a ray is in the relative interior of a selected
side, the point of origin lies in the incident triangle on its side.
The ray cannot leave that triangle before its first cut. -/
theorem point_in_left_triangle_of_first_hit (M : Set (Set Point))
    (i j k : Corner (V := V))
    (hAB : closedSegment (T.corner i) (T.corner j) ∈ M)
    (hAC : closedSegment (T.corner i) (T.corner k) ∈ M)
    (hBC : closedSegment (T.corner j) (T.corner k) ∈ M)
    (hd : 0 < triangleDet (T.corner i) (T.corner j) (T.corner k))
    (x y : Point) (t : ℝ) (ht : 0 < t)
    (hpos : 0 < triangleDet (T.corner i) (T.corner j) x)
    (hz : segmentPoint x y t ∈ closedSegment (T.corner i) (T.corner j))
    (hzn : segmentPoint x y t ∉ Set.range T.corner)
    (hclear : ∀ s ∈ Set.Ico (0:ℝ) t, segmentPoint x y s ∉ meshCuts M) :
    x ∈ openTriangle (T.corner i) (T.corner j) (T.corner k) := by
  let A := T.corner i
  let B := T.corner j
  let K := T.corner k
  let z := segmentPoint x y t
  have hbd := T.selected_triangle_boundary_subset_meshCuts M i j k hAB hAC hBC
  have hxn : x ∉ meshCuts M := by
    have hh := hclear 0 ⟨le_rfl,ht⟩
    rwa [segmentPoint_zero] at hh
  by_contra hno
  have hxnc : x ∉ closedTriangle A B K hd.ne' := by
    intro hc
    exact hxn (hbd ((closedTriangle_diff_openTriangle A B K hd.ne') ▸
      (show x ∈ closedTriangle A B K hd.ne' \ openTriangle A B K from ⟨hc,hno⟩)))
  obtain ⟨u,hu,hwo⟩ := exists_enter_triangle_from_base hd hz
    (fun he => hzn ⟨i,he.symm⟩) (fun he => hzn ⟨j,he.symm⟩) hpos
  let w := segmentPoint z x u
  obtain ⟨v,hv,hwb,_,_⟩ := segment_unique_triangle_exit A B K w x hd.ne' hwo hxnc
  let r := (1-v)*((1-u)*t)
  have hr0 : 0 < r := mul_pos (sub_pos.mpr hv.2) (mul_pos (sub_pos.mpr hu.2) ht)
  have hrt : r < t := by
    have h1 : (1-u)*t < t := by nlinarith [mul_pos hu.1 ht]
    have h2 : (1-v)*((1-u)*t) < (1-u)*t := by
      have hp := mul_pos (sub_pos.mpr hu.2) ht
      nlinarith [mul_pos hv.1 hp]
    exact h2.trans h1
  have he : segmentPoint w x v = segmentPoint x y r := by
    dsimp [w,z,r]
    rw [segmentPoint_backtrack,segmentPoint_backtrack]
  have hm : segmentPoint w x v ∈ meshCuts M :=
    hbd ((closedTriangle_diff_openTriangle A B K hd.ne') ▸ hwb)
  exact hclear r ⟨hr0.le,hrt⟩ (he ▸ hm)

/-- Global face coverage, without assuming a triangulation. Every
point of the holed region off the actual finite maximal cut mesh lies
in an empty, selected triangular cycle contained in the region. -/
theorem maximal_mesh_face_coverage (M : Set (Set Point))
    (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner)
    (x : Point) (hx : x ∈ T.meshRegion) (hxn : x ∉ meshCuts M) :
    ∃ i j k : Corner (V := V),
      0 < triangleDet (T.corner i) (T.corner j) (T.corner k) ∧
      closedSegment (T.corner i) (T.corner j) ∈ M ∧
      closedSegment (T.corner i) (T.corner k) ∈ M ∧
      closedSegment (T.corner j) (T.corner k) ∈ M ∧
      (∀ s ∈ M, Disjoint s (openTriangle (T.corner i) (T.corner j) (T.corner k))) ∧
      openTriangle (T.corner i) (T.corner j) (T.corner k) ⊆ T.meshRegion ∧
      x ∈ openTriangle (T.corner i) (T.corner j) (T.corner k) := by
  obtain ⟨y,t,ht,hgen,hhit,hclear,hzn⟩ :=
    T.exists_generic_first_mesh_hit M hB hM hsub x hx.1 hxn
  obtain ⟨i,j,hij,hAB,hz,hpos⟩ :=
    T.generic_hit_oriented_side M hsub x y t ht.1 hgen hhit hzn
  obtain ⟨k,hk,_⟩ := T.exists_unique_left_triangle M hB hM hsub hcompat hmax i j hij hAB
    (T.exists_positive_corner_of_outer_point i j x hx.1 hpos)
  obtain ⟨hdet,hAC,hBC,hno⟩ := hk
  have hik : i ≠ k := by
    intro he
    rw [← he,triangleDet_self_left] at hdet
    exact (lt_irrefl _) hdet
  have hjk : j ≠ k := by
    intro he
    rw [← he,triangleDet_self_right] at hdet
    exact (lt_irrefl _) hdet
  have hxo := T.point_in_left_triangle_of_first_hit M i j k hAB hAC hBC hdet
    x y t ht.1 hpos hz hzn hclear
  have hnotHole (v : V) : ¬ (i.1 = some v ∧ j.1 = some v ∧ k.1 = some v) := by
    rintro ⟨hi,hj,hk⟩
    have hcontain := closedTriangle_subset_convex hdet.ne'
      (closedTriangle_convex _ _ _ (T.positive (some v)).ne')
      ((T.corner_mem_inner_closed_iff i v).mpr hi)
      ((T.corner_mem_inner_closed_iff j v).mpr hj)
      ((T.corner_mem_inner_closed_iff k v).mpr hk)
    have hxc : x ∈ T.triangleClosed (some v) :=
      hcontain (openTriangle_subset_closedTriangle _ _ _ hdet.ne' hxo)
    have hxno : x ∉ T.triangleOpen (some v) :=
      fun h => hx.2 (Set.mem_iUnion.mpr ⟨v,h⟩)
    have hbd : x ∈ closedSegment (T.A (some v)) (T.B (some v)) ∪
      closedSegment (T.B (some v)) (T.H (some v)) ∪ closedSegment (T.H (some v)) (T.A (some v)) :=
      (closedTriangle_diff_openTriangle _ _ _ (T.positive (some v)).ne') ▸
        (show x ∈ T.triangleClosed (some v) \ T.triangleOpen (some v) from ⟨hxc,hxno⟩)
    exact hxn (T.triangleBoundary_subset_meshCuts M hB (some v) hbd)
  exact ⟨i,j,k,hdet,hAB,hAC,hBC,hno,T.empty_triangle_inside_mesh M hB i j k hij hjk hik hno hnotHole,hxo⟩

end GenericTriangleSystem
end PSS.Topology
