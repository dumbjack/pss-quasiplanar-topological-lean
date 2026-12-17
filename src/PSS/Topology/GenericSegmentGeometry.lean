module

public import PSS.Topology.GlobalGenericTriangles

@[expose] public section
noncomputable section
namespace PSS.Topology

theorem closedSegment_symm (x y : Point) : closedSegment x y = closedSegment y x := by
  simp only [closedSegment_eq_segment]
  rw [segment_symm]

theorem triangleDet_segmentPoint_affine (A B x y : Point) (t : ℝ) :
    triangleDet A B (segmentPoint x y t) =
      (1-t)*triangleDet A B x+t*triangleDet A B y := by
  simp only [triangleDet,segmentPoint]
  ring

theorem triangleDet_self_left (x y : Point) : triangleDet x y x = 0 := by
  simp [triangleDet]

theorem triangleDet_self_right (x y : Point) : triangleDet x y y = 0 := by
  simp [triangleDet,mul_comm]

theorem triangleDet_zero_of_mem_segment {x y z : Point}
    (hz : z ∈ closedSegment x y) : triangleDet x y z = 0 := by
  obtain ⟨t,ht,rfl⟩ := hz
  exact triangleDet_segmentPoint _ _ _

theorem segmentPoint_injective (x y : Point) (hne : x ≠ y) :
    Function.Injective (segmentPoint x y) := by
  intro s t he
  by_contra hn
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  change (1-s)*x.1+s*y.1 = (1-t)*x.1+t*y.1 at h1
  change (1-s)*x.2+s*y.2 = (1-t)*x.2+t*y.2 at h2
  have hst : s-t ≠ 0 := sub_ne_zero.mpr hn
  have h1' : (s-t)*(y.1-x.1) = 0 := by linarith
  have h2' : (s-t)*(y.2-x.2) = 0 := by linarith
  exact hne (Prod.ext
    (sub_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left hst)).symm
    (sub_eq_zero.mp ((mul_eq_zero.mp h2').resolve_left hst)).symm)

/-- Two straight sides sharing one endpoint and having noncollinear
other endpoints cannot meet anywhere else. -/
theorem shared_endpoint_segment_meet {A B C z : Point}
    (hd : triangleDet A B C ≠ 0)
    (hAB : z ∈ closedSegment A B) (hAC : z ∈ closedSegment A C) : z = A := by
  have h0 := triangleDet_zero_of_mem_segment hAB
  obtain ⟨t,ht,rfl⟩ := hAC
  rw [triangleDet_segmentPoint_affine,triangleDet_self_left, mul_zero,zero_add] at h0
  have ht0 : t = 0 := (mul_eq_zero.mp h0).resolve_right hd
  rw [ht0,segmentPoint_zero]

theorem shared_endpoint_segment_inter {A B C : Point}
    (hd : triangleDet A B C ≠ 0) :
    closedSegment A B ∩ closedSegment A C = {A} := by
  ext z
  constructor
  · rintro ⟨h1,h2⟩
    exact shared_endpoint_segment_meet hd h1 h2
  · intro hz
    have he : z = A := hz
    subst z
    exact ⟨closedSegment_left _ _,closedSegment_left _ _⟩

theorem segment_no_endpoint_on_other {A B C : Point}
    (hd : triangleDet A B C ≠ 0) : C ∉ closedSegment A B :=
  fun h => hd (triangleDet_zero_of_mem_segment h)

/-- In a generic four-corner configuration, all intersections between
segments with disjoint endpoints are strict interior intersections. -/
theorem segment_meet_strict_params {A B C D z : Point}
    (hABC : triangleDet A B C ≠ 0) (hABD : triangleDet A B D ≠ 0)
    (hCDA : triangleDet C D A ≠ 0) (hCDB : triangleDet C D B ≠ 0)
    (hz1 : z ∈ closedSegment A B) (hz2 : z ∈ closedSegment C D) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1, ∃ t ∈ Set.Ioo (0:ℝ) 1,
      segmentPoint A B s = z ∧ segmentPoint C D t = z := by
  obtain ⟨s,hs,he⟩ := hz1
  obtain ⟨t,ht,hf⟩ := hz2
  refine ⟨s,⟨?_,?_⟩,t,⟨?_,?_⟩,he,hf⟩
  · apply lt_of_le_of_ne hs.1
    intro hh
    rw [← hh,segmentPoint_zero] at he
    exact hCDA (triangleDet_zero_of_mem_segment (show A ∈ closedSegment C D from he.symm ▸ ⟨t,ht,hf⟩))
  · apply lt_of_le_of_ne hs.2
    intro hh
    rw [hh,segmentPoint_one] at he
    exact hCDB (triangleDet_zero_of_mem_segment (show B ∈ closedSegment C D from he.symm ▸ ⟨t,ht,hf⟩))
  · apply lt_of_le_of_ne ht.1
    intro hh
    rw [← hh,segmentPoint_zero] at hf
    exact hABC (triangleDet_zero_of_mem_segment (show C ∈ closedSegment A B from hf.symm ▸ ⟨s,hs,he⟩))
  · apply lt_of_le_of_ne ht.2
    intro hh
    rw [hh,segmentPoint_one] at hf
    exact hABD (triangleDet_zero_of_mem_segment (show D ∈ closedSegment A B from hf.symm ▸ ⟨s,hs,he⟩))

/-- If two segment interiors intersect, their endpoints lie on
opposite open sides of the other supporting line, provided neither
endpoint is on that line. -/
theorem opposite_dets_of_segment_intersection {A B C D z : Point}
    (hABC : triangleDet A B C ≠ 0) (hABD : triangleDet A B D ≠ 0)
    (hCDA : triangleDet C D A ≠ 0) (hCDB : triangleDet C D B ≠ 0)
    (hz1 : z ∈ closedSegment A B) (hz2 : z ∈ closedSegment C D) :
    triangleDet A B C * triangleDet A B D < 0 ∧
      triangleDet C D A * triangleDet C D B < 0 := by
  obtain ⟨s,hs,t,ht,he,hf⟩ := segment_meet_strict_params hABC hABD hCDA hCDB hz1 hz2
  have h1 := triangleDet_zero_of_mem_segment hz1
  have h2 := triangleDet_zero_of_mem_segment hz2
  rw [← hf,triangleDet_segmentPoint_affine] at h1
  rw [← he,triangleDet_segmentPoint_affine] at h2
  have aux (u x y : ℝ) (hu : u ∈ Set.Ioo (0:ℝ) 1) (hx : x ≠ 0) (hy : y ≠ 0)
      (h : (1-u)*x+u*y=0) : x*y < 0 := by
    rcases lt_or_gt_of_ne hx with hx' | hx'
    · have hy' : 0 < y := by
        by_contra! hn
        have ha := mul_neg_of_pos_of_neg (sub_pos.mpr hu.2) hx'
        have hb := mul_nonpos_of_nonneg_of_nonpos hu.1.le hn
        linarith
      exact mul_neg_of_neg_of_pos hx' hy'
    · have hy' : y < 0 := by
        by_contra! hn
        have ha := mul_pos (sub_pos.mpr hu.2) hx'
        have hb := mul_nonneg hu.1.le hn
        linarith
      exact mul_neg_of_pos_of_neg hx' hy'
  exact ⟨aux t _ _ ht hABC hABD h1,aux s _ _ hs hCDA hCDB h2⟩


theorem opposite_product_parameter (x y : ℝ) (h : x*y < 0) :
    x-y ≠ 0 ∧ x/(x-y) ∈ Set.Ioo (0:ℝ) 1 := by
  rcases mul_neg_iff.mp h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have hd : 0 < x-y := by linarith
    exact ⟨hd.ne',div_pos hx hd,(div_lt_iff₀ hd).mpr (by linarith)⟩
  · have hd : x-y < 0 := by linarith
    exact ⟨hd.ne,div_pos_of_neg_of_neg hx hd,(div_lt_iff_of_neg hd).mpr (by linarith)⟩

/-- The exact orientation test for crossing straight segments.
The reverse direction constructs both intersection parameters. -/
theorem segment_intersection_of_opposite_dets {A B C D : Point}
    (h1 : triangleDet A B C * triangleDet A B D < 0)
    (h2 : triangleDet C D A * triangleDet C D B < 0) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1, ∃ t ∈ Set.Ioo (0:ℝ) 1,
      segmentPoint A B s = segmentPoint C D t := by
  let a := triangleDet A B C
  let b := triangleDet A B D
  let c := triangleDet C D A
  let d := triangleDet C D B
  obtain ⟨hab,ht⟩ := opposite_product_parameter a b h1
  obtain ⟨hcd,hs⟩ := opposite_product_parameter c d h2
  refine ⟨c/(c-d),hs,a/(a-b),ht,?_⟩
  apply Prod.ext <;> simp only [segmentPoint] <;> field_simp [hab,hcd] <;>
    dsimp [a,b,c,d,triangleDet] <;> ring

theorem segment_intersection_iff_opposite_dets {A B C D : Point}
    (hABC : triangleDet A B C ≠ 0) (hABD : triangleDet A B D ≠ 0)
    (hCDA : triangleDet C D A ≠ 0) (hCDB : triangleDet C D B ≠ 0) :
    ¬ Disjoint (closedSegment A B) (closedSegment C D) ↔
      triangleDet A B C * triangleDet A B D < 0 ∧
      triangleDet C D A * triangleDet C D B < 0 := by
  constructor
  · intro h
    by_contra hn
    apply h
    apply Set.disjoint_left.mpr
    intro z hz1 hz2
    exact hn (opposite_dets_of_segment_intersection hABC hABD hCDA hCDB hz1 hz2)
  · rintro ⟨h1,h2⟩ hdis
    obtain ⟨s,hs,t,ht,he⟩ := segment_intersection_of_opposite_dets h1 h2
    exact (Set.disjoint_left.mp hdis) ⟨s,Set.Ioo_subset_Icc_self hs,rfl⟩
      ⟨t,Set.Ioo_subset_Icc_self ht,he.symm⟩

end PSS.Topology
