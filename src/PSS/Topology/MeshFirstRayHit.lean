module

public import PSS.Topology.MeshTriangleIncidence

@[expose] public section

noncomputable section
namespace PSS.Topology

theorem det_pos_on_ray {A B C : Point} (h : 0 < triangleDet A B C)
    {t : ℝ} (ht : 0 < t) : 0 < triangleDet A B (segmentPoint A C t) := by
  rw [triangleDet_segmentPoint_affine,triangleDet_self_left,mul_zero,zero_add]
  exact mul_pos ht h

theorem segmentPoint_subray (A B : Point) (s t : ℝ) :
    segmentPoint A (segmentPoint A B s) t = segmentPoint A B (t*s) := by
  apply Prod.ext <;> simp [segmentPoint] <;> ring

theorem point_not_in_open_ray_of_no_hit {A B : Point} {S : Set Point}
    {u : ℝ} (hu : 0 < u)
    (H : ∀ t ∈ Set.Ioo (0:ℝ) u, segmentPoint A B t ∉ S)
    {x : Point} (hx : x ∈ closedSegment A (segmentPoint A B u))
    (hA : x ≠ A) (hX : x ≠ segmentPoint A B u) :
    x ∉ S := by
  obtain ⟨s,hs,rfl⟩ := hx
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 (by
    intro h
    apply hA
    rw [← h,segmentPoint_zero])
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 (by
    intro h
    apply hX
    rw [h,segmentPoint_one])
  rw [segmentPoint_subray]
  exact H _ ⟨mul_pos hs0 hu,by have h := mul_lt_mul_of_pos_right hs1 hu; simpa using h⟩

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)

theorem corner_mem_meshCuts (M : Set (Set Point))
    (hB : T.boundarySegments ⊆ M) (i : Corner (V := V)) :
    T.corner i ∈ meshCuts M := by
  exact Set.mem_iUnion.mpr ⟨⟨T.boundarySide i,hB ⟨i,rfl⟩⟩,closedSegment_left _ _⟩

/-- A ray to any positive-side corner hits the mesh at a first strictly
positive parameter if the origin has no selected positive-side
neighbor. All incident selected edges lie on the other side. -/
theorem exists_first_mesh_hit_without_neighbor (M : Set (Set Point))
    (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments)
    (i j k : Corner (V := V))
    (hk : 0 < triangleDet (T.corner i) (T.corner j) (T.corner k))
    (hn : ¬ ∃ l : Corner (V := V), closedSegment (T.corner i) (T.corner l) ∈ M ∧
      0 < triangleDet (T.corner i) (T.corner j) (T.corner l)) :
    ∃ t ∈ Set.Ioc (0:ℝ) 1, segmentPoint (T.corner i) (T.corner k) t ∈ meshCuts M ∧
      ∀ s ∈ Set.Ioo (0:ℝ) t, segmentPoint (T.corner i) (T.corner k) s ∉ meshCuts M := by
  let A := T.corner i
  let B := T.corner j
  let K := T.corner k
  let f := segmentPoint A K
  let S := ⋃ s : {s : M // A ∉ s.val}, s.val.val
  have hS : IsClosed S := by
    letI : Finite M := hM
    exact isClosed_iUnion_of_finite (fun s : {s : M // A ∉ s.val} =>
      T.candidate_segment_closed (hsub s.val.property))
  have hA : A ∉ S := by
    intro hm
    obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hm
    exact s.property hs
  have hpos (z : Point) (hz : z ∈ meshCuts M)
      (hp : 0 < triangleDet A B z) : z ∈ S := by
    obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hz
    by_cases hA : A ∈ s.val
    · obtain ⟨⟨u,v,huv,he⟩,_⟩ := hsub s.property
      rw [he] at hA hs
      have hi := (T.corner_mem_segment_iff u v i huv).mp hA
      rcases hi with h | h
      · subst u
        have hv : triangleDet A B (T.corner v) ≤ 0 :=
          le_of_not_gt (fun hv => hn ⟨v,he ▸ s.property,hv⟩)
        obtain ⟨t,ht,rfl⟩ := hs
        rw [triangleDet_segmentPoint_affine,triangleDet_self_left,mul_zero,zero_add] at hp
        exact False.elim ((not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ht.1 hv)) hp)
      · subst v
        have hu : triangleDet A B (T.corner u) ≤ 0 :=
          le_of_not_gt (fun hu => hn ⟨u,(closedSegment_symm _ _) ▸ (he ▸ s.property),hu⟩)
        obtain ⟨t,ht,rfl⟩ := hs
        rw [triangleDet_segmentPoint_affine,triangleDet_self_left,mul_zero,add_zero] at hp
        exact False.elim ((not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hu)) hp)
    · exact Set.mem_iUnion.mpr ⟨⟨s,hA⟩,hs⟩
  have hK : K ∈ S := hpos K (T.corner_mem_meshCuts M hB k) hk
  let U := Set.Icc (0:ℝ) 1 ∩ f ⁻¹' S
  have hf : Continuous f := by dsimp [f]; unfold segmentPoint; fun_prop
  have hU : IsCompact U := isCompact_Icc.inter_right (hS.preimage hf)
  obtain ⟨t,ht,hmin⟩ := hU.exists_isMinOn
    ⟨1,by norm_num,by change f 1 ∈ S; rw [show f 1 = K from segmentPoint_one _ _]; exact hK⟩
    continuous_id.continuousOn
  have ht0 : 0 < t := lt_of_le_of_ne ht.1.1 (by
    intro he
    have hmem := ht.2
    change f t ∈ S at hmem
    rw [← he,show f 0 = A from segmentPoint_zero _ _] at hmem
    exact hA hmem)
  have htM : f t ∈ meshCuts M := by
    obtain ⟨s,hs⟩ := Set.mem_iUnion.mp ht.2
    exact Set.mem_iUnion.mpr ⟨s.val,hs⟩
  refine ⟨t,⟨ht0,ht.1.2⟩,htM,?_⟩
  intro s hs hmem
  have hsS := hpos (f s) hmem (det_pos_on_ray hk hs.1)
  exact (not_lt_of_ge (hmin (show s ∈ U from ⟨⟨hs.1.le,hs.2.le.trans ht.1.2⟩,hsS⟩))) hs.2

/-- A first ray hit at a corner gives a selected chord by saturation. -/
theorem first_hit_corner_visible (M : Set (Set Point))
    (hsat : ∀ i j : Corner (V := V), i ≠ j →
      (∀ s ∈ M, closedSegment (T.corner i) (T.corner j) ≠ s →
        T.sideCompatibility (closedSegment (T.corner i) (T.corner j)) s) →
      closedSegment (T.corner i) (T.corner j) ∈ M)
    (i j k l : Corner (V := V))
    (hk : 0 < triangleDet (T.corner i) (T.corner j) (T.corner k))
    {t : ℝ} (ht : 0 < t)
    (hl : T.corner l = segmentPoint (T.corner i) (T.corner k) t)
    (hclear : ∀ s ∈ Set.Ioo (0:ℝ) t,
      segmentPoint (T.corner i) (T.corner k) s ∉ meshCuts M) :
    closedSegment (T.corner i) (T.corner l) ∈ M ∧
      0 < triangleDet (T.corner i) (T.corner j) (T.corner l) := by
  have hpos : 0 < triangleDet (T.corner i) (T.corner j) (T.corner l) :=
    hl.symm ▸ det_pos_on_ray hk ht
  have hil : i ≠ l := by
    intro he
    rw [← he,triangleDet_self_left] at hpos
    exact (lt_irrefl _) hpos
  refine ⟨hsat i l hil ?_,hpos⟩
  intro s hs _ z hz
  by_contra hn
  have hzA : z ≠ T.corner i := fun he => hn ⟨i,he.symm⟩
  have hzL : z ≠ T.corner l := fun he => hn ⟨l,he.symm⟩
  have hno := point_not_in_open_ray_of_no_hit ht hclear
    (show z ∈ closedSegment (T.corner i) (segmentPoint (T.corner i) (T.corner k) t) from hl ▸ hz.1)
    hzA (hl ▸ hzL)
  exact hno (Set.mem_iUnion.mpr ⟨⟨s,hs⟩,hz.2⟩)

end GenericTriangleSystem
end PSS.Topology
