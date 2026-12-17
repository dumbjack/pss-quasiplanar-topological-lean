module

public import PSS.Topology.MeshLeftTriangle

@[expose] public section

noncomputable section
namespace PSS.Topology

theorem det_collinear_trans {A B x y : Point} (hne : A ≠ B)
    (hx : triangleDet A B x = 0) (hy : triangleDet A B y = 0) :
    triangleDet x A y = 0 := by
  have h1 : (B.1-A.1)*triangleDet x A y =
      (y.1-A.1)*triangleDet A B x-(x.1-A.1)*triangleDet A B y := by
    unfold triangleDet; ring
  have h2 : (B.2-A.2)*triangleDet x A y =
      (y.2-A.2)*triangleDet A B x-(x.2-A.2)*triangleDet A B y := by
    unfold triangleDet; ring
  rw [hx,hy,mul_zero,mul_zero,sub_self] at h1 h2
  by_contra hn
  have hx' := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hn)
  have hy' := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hn)
  exact hne (Prod.ext hx'.symm hy'.symm)

theorem det_nonpos_halfplane_convex (A B : Point) :
    Convex ℝ {z : Point | triangleDet A B z ≤ 0} := by
  rw [convex_iff_segment_subset]
  intro x hx y hy z hz
  rw [← closedSegment_eq_segment] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  change triangleDet A B (segmentPoint x y t) ≤ 0
  rw [triangleDet_segmentPoint_affine]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hx)
    (mul_nonpos_of_nonneg_of_nonpos ht.1 hy)

theorem exists_enter_triangle_from_base {A B C z x : Point}
    (hd : 0 < triangleDet A B C) (hz : z ∈ closedSegment A B)
    (hA : z ≠ A) (hB : z ≠ B) (hx : 0 < triangleDet A B x) :
    ∃ u ∈ Set.Ioo (0:ℝ) 1, segmentPoint z x u ∈ openTriangle A B C := by
  let φ := triangleChart A B C hd.ne'
  have hzX := triangleChart_interior_base hd.ne' hz hA hB
  have hzY : (φ z).2 = 0 := by
    obtain ⟨t,ht,rfl⟩ := hz
    change (triangleChart A B C hd.ne' (segmentPoint A B t)).2 = 0
    rw [triangleChart_segmentPoint,triangleChart_A,triangleChart_B]
    simp [segmentPoint]
  have hxY : 0 < (φ x).2 := by
    change 0 < (triangleChart A B C hd.ne' x).2
    rw [(triangleDet_chart_coordinates _ _ _ _ hd.ne').2.1]
    exact div_pos hx hd
  let f := fun u : ℝ => φ (segmentPoint z x u)
  let E : Set ℝ := {u | 0 < (f u).1 ∧ (f u).1+(f u).2 < 1}
  have hf : Continuous f := φ.continuous.comp (by unfold segmentPoint; fun_prop)
  have hE : IsOpen E :=
    (isOpen_lt (f := fun _ : ℝ => (0:ℝ)) continuous_const hf.fst).inter
      (isOpen_lt (g := fun _ : ℝ => (1:ℝ)) (hf.fst.add hf.snd) continuous_const)
  have h0 : (0:ℝ) ∈ E := by
    change 0 < (φ (segmentPoint z x 0)).1 ∧
      (φ (segmentPoint z x 0)).1+(φ (segmentPoint z x 0)).2 < 1
    rw [segmentPoint_zero,hzY,add_zero]
    exact hzX
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hE 0 h0
  let u := min ε 1/2
  have hu : 0 < u := by dsimp [u]; positivity
  have huε : u < ε := by
    have h := min_le_left ε (1:ℝ)
    dsimp [u] at hu ⊢
    linarith
  have hu1 : u < 1 := by
    have h := min_le_right ε (1:ℝ)
    dsimp [u] at hu ⊢
    linarith
  have huE := hsub (show u ∈ Metric.ball (0:ℝ) ε from by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hu]
    exact huε)
  refine ⟨u,⟨hu,hu1⟩,(mem_openTriangle_iff_chart A B C _ hd.ne').mpr ⟨huE.1,?_,huE.2⟩⟩
  rw [triangleChart_segmentPoint]
  change 0 < (1-u)*(φ z).2+u*(φ x).2
  rw [hzY,mul_zero,zero_add]
  exact mul_pos hu hxY

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)

theorem meshCuts_closed (M : Set (Set Point)) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) : IsClosed (meshCuts M) := by
  letI : Finite M := hM
  exact isClosed_iUnion_of_finite (fun s : M => T.candidate_segment_closed (hsub s.property))

theorem triangleBoundary_subset_meshCuts (M : Set (Set Point))
    (hB : T.boundarySegments ⊆ M) (i : Option V) :
    triangleBoundary (T.A i) (T.B i) (T.H i) ⊆ meshCuts M := by
  intro z hz
  change z ∈ closedSegment (T.A i) (T.B i) ∪ closedSegment (T.B i) (T.H i) ∪
    closedSegment (T.H i) (T.A i) at hz
  rcases hz with (h | h) | h
  · exact Set.mem_iUnion.mpr ⟨⟨T.boundarySide (i,0),hB ⟨(i,0),rfl⟩⟩,h⟩
  · exact Set.mem_iUnion.mpr ⟨⟨T.boundarySide (i,1),hB ⟨(i,1),rfl⟩⟩,h⟩
  · exact Set.mem_iUnion.mpr ⟨⟨T.boundarySide (i,2),hB ⟨(i,2),rfl⟩⟩,h⟩

/-- From any point off the mesh, shoot a line through no mesh corner
to a point outside the outer triangle. The first hit is strictly
positive and in the relative interior of a selected side. -/
theorem exists_generic_first_mesh_hit (M : Set (Set Point))
    (hB : T.boundarySegments ⊆ M) (hM : M.Finite) (hsub : M ⊆ T.candidateSegments)
    (x : Point) (hx : x ∈ T.triangleClosed none) (hxn : x ∉ meshCuts M) :
    ∃ y : Point, ∃ t ∈ Set.Ioc (0:ℝ) 1,
      (∀ i : Corner (V := V), triangleDet x (T.corner i) y ≠ 0) ∧
      segmentPoint x y t ∈ meshCuts M ∧
      (∀ s ∈ Set.Ico (0:ℝ) t, segmentPoint x y s ∉ meshCuts M) ∧
      segmentPoint x y t ∉ Set.range T.corner := by
  let A := T.A none
  let B := T.B none
  let H := T.H none
  let hd := (T.positive none).ne'
  let φ := triangleChart A B H hd
  let p := φ.symm (2,2)
  have hpn : p ∉ T.triangleClosed none := by
    intro hp
    change 0 ≤ (φ p).1 ∧ 0 ≤ (φ p).2 ∧ (φ p).1+(φ p).2 ≤ 1 at hp
    rw [show φ p = (2,2) from φ.apply_symm_apply _] at hp
    norm_num at hp
  have hClosed : IsClosed (T.triangleClosed none) := closedTriangle_closed _ _ _ _
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hClosed.isOpen_compl p hpn
  have hne (i : Corner (V := V)) : x ≠ T.corner i :=
    fun he => hxn (he ▸ T.corner_mem_meshCuts M hB i)
  obtain ⟨y,hy,_,hgen⟩ := exists_point_avoiding_lines (fun _ : Corner (V := V) => x)
    T.corner hne (∅ : Set Point) Set.finite_empty p ε hε
  have hyn : y ∉ T.triangleClosed none := hball hy
  have hxo : x ∈ T.triangleOpen none := by
    by_contra hn
    have h := (closedTriangle_diff_openTriangle A B H hd) ▸
      (show x ∈ closedTriangle A B H hd \ openTriangle A B H from ⟨hx,hn⟩)
    exact hxn (T.triangleBoundary_subset_meshCuts M hB none h)
  obtain ⟨u,hu,hbd,_,_⟩ := segment_unique_triangle_exit A B H x y hd hxo hyn
  have huB : segmentPoint x y u ∈ closedSegment A B ∪ closedSegment B H ∪ closedSegment H A :=
    (closedTriangle_diff_openTriangle A B H hd) ▸ hbd
  have huM : segmentPoint x y u ∈ meshCuts M :=
    T.triangleBoundary_subset_meshCuts M hB none huB
  let f := segmentPoint x y
  let S := Set.Icc (0:ℝ) 1 ∩ f ⁻¹' meshCuts M
  have hf : Continuous f := by dsimp [f]; unfold segmentPoint; fun_prop
  have hS : IsCompact S := isCompact_Icc.inter_right ((T.meshCuts_closed M hM hsub).preimage hf)
  obtain ⟨t,ht,hmin⟩ := hS.exists_isMinOn ⟨u,Set.Ioo_subset_Icc_self hu,huM⟩ continuous_id.continuousOn
  have ht0 : 0 < t := lt_of_le_of_ne ht.1.1 (by
    intro he
    have hh := ht.2
    change f t ∈ meshCuts M at hh
    rw [← he,show f 0 = x from segmentPoint_zero _ _] at hh
    exact hxn hh)
  refine ⟨y,t,⟨ht0,ht.1.2⟩,hgen,ht.2,?_,?_⟩
  · intro s hs hmem
    exact (not_lt_of_ge (hmin (show s ∈ S from ⟨⟨hs.1,hs.2.le.trans ht.1.2⟩,hmem⟩))) hs.2
  · rintro ⟨i,he⟩
    apply hgen i
    rw [he,triangleDet_swap_last]
    exact neg_eq_zero.mpr (triangleDet_segmentPoint _ _ _)

theorem exists_positive_corner_of_outer_point (i j : Corner (V := V))
    (x : Point) (hx : x ∈ T.triangleClosed none)
    (hpos : 0 < triangleDet (T.corner i) (T.corner j) x) :
    ∃ k : Corner (V := V), 0 < triangleDet (T.corner i) (T.corner j) (T.corner k) := by
  by_contra! hn
  let S : Set Point := {z | triangleDet (T.corner i) (T.corner j) z ≤ 0}
  have hS := closedTriangle_subset_convex (T.positive none).ne'
    (det_nonpos_halfplane_convex (T.corner i) (T.corner j))
    (show T.A none ∈ S from hn (none,0)) (show T.B none ∈ S from hn (none,1))
    (show T.H none ∈ S from hn (none,2))
  exact (not_lt_of_ge (hS hx)) hpos

end GenericTriangleSystem
end PSS.Topology
