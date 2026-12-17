module

public import PSS.Topology.MeshOrientedFaceCount

@[expose] public section

noncomputable section
namespace PSS.Topology
variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)

def cornerRank (i : Corner (V := V)) : ℕ :=
  (Fintype.equivFin (Corner (V := V)) i).val

theorem cornerRank_injective : Function.Injective (cornerRank (V := V)) := by
  intro i j he
  exact (Fintype.equivFin (Corner (V := V))).injective (Fin.ext he)

def canonicalFaces (M : Set (Set Point)) : Finset (Triple (V := V)) :=
  (T.orientedFaces M).filter (fun p =>
    cornerRank p.1 < cornerRank p.2.1 ∧ cornerRank p.1 < cornerRank p.2.2)

theorem mem_canonicalFaces {M : Set (Set Point)} {p : Triple (V := V)} :
    p ∈ T.canonicalFaces M ↔ T.EmptyFace M p.1 p.2.1 p.2.2 ∧
      cornerRank p.1 < cornerRank p.2.1 ∧ cornerRank p.1 < cornerRank p.2.2 := by
  simp [canonicalFaces,T.mem_orientedFaces]

def faceRotation (p : Triple (V := V)) (r : Fin 3) : Triple (V := V) :=
  if r = 0 then p else if r = 1 then rotate p else rotate (rotate p)

theorem faceRotation_mem {M : Set (Set Point)} (p : ↥(T.canonicalFaces M)) (r : Fin 3) :
    faceRotation p.val r ∈ T.orientedFaces M := by
  have hp := T.mem_orientedFaces.mpr (T.mem_canonicalFaces.mp p.property).1
  fin_cases r
  · simpa [faceRotation] using hp
  · simpa [faceRotation] using T.rotate_mem_orientedFaces hp
  · simpa [faceRotation] using T.rotate_mem_orientedFaces (T.rotate_mem_orientedFaces hp)

def canonicalRotationMap (M : Set (Set Point)) :
    ↥(T.canonicalFaces M) × Fin 3 → ↥(T.orientedFaces M) :=
  fun p => ⟨faceRotation p.1.val p.2,T.faceRotation_mem p.1 p.2⟩

theorem canonicalRotationMap_injective (M : Set (Set Point)) :
    Function.Injective (T.canonicalRotationMap M) := by
  rintro ⟨p,r⟩ ⟨q,s⟩ he
  have hp := (T.mem_canonicalFaces.mp p.property).2
  have hq := (T.mem_canonicalFaces.mp q.property).2
  have he' : faceRotation p.val r = faceRotation q.val s := congrArg Subtype.val he
  have hpne := (T.mem_canonicalFaces.mp p.property).1.indices_ne T
  have hqne := (T.mem_canonicalFaces.mp q.property).1.indices_ne T
  rcases p with ⟨⟨a,b,c⟩,hpa⟩
  rcases q with ⟨⟨d,e,f⟩,hqa⟩
  change cornerRank a < cornerRank b ∧ cornerRank a < cornerRank c at hp
  change cornerRank d < cornerRank e ∧ cornerRank d < cornerRank f at hq
  fin_cases r <;> fin_cases s
  all_goals
    simp [faceRotation,rotate] at he'
  all_goals
    first
    | obtain ⟨h1,h2,h3⟩ := he'
      subst_vars
      rfl
    | exfalso
      obtain ⟨h1,h2,h3⟩ := he'
      subst_vars
      omega

/-- A canonical face uses the least-ranked corner as its origin.
Its three rotations are distinct, so the true face count is linear. -/
theorem canonicalFaces_card_le (M : Set (Set Point)) :
    (T.canonicalFaces M).card ≤ 2*Fintype.card (Corner (V := V)) := by
  have h := Fintype.card_le_of_injective (T.canonicalRotationMap M) (T.canonicalRotationMap_injective M)
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Fintype.card_coe] at h
  have h' := T.orientedFaces_card_le M
  omega

theorem exists_third_corner (i j : Corner (V := V)) (hij : i ≠ j) :
    ∃ k : Corner (V := V), i ≠ k ∧ j ≠ k := by
  classical
  by_contra! hn
  have hsub : (Finset.univ : Finset (Corner (V := V))) ⊆ {i,j} := by
    intro k hk
    by_cases he : i = k
    · simp [he]
    · have he' := hn k he
      simp [he']
  have hc := Finset.card_le_card hsub
  rw [Finset.card_univ,Finset.card_pair hij,Fintype.card_prod,Fintype.card_option,Fintype.card_fin] at hc
  omega

theorem selected_segment_has_oriented_face (M : Set (Set Point))
    (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner)
    (s : M) :
    ∃ p ∈ T.orientedFaces M, s.val = closedSegment (T.corner p.1) (T.corner p.2.1) := by
  obtain ⟨⟨i,j,hij,he⟩,_⟩ := hsub s.property
  have hsel : closedSegment (T.corner i) (T.corner j) ∈ M := he ▸ s.property
  obtain ⟨k,hik,hjk⟩ := exists_third_corner i j hij
  rcases lt_or_gt_of_ne (T.triples_generic i j k hij hjk hik) with hneg | hpos
  · have hpos : 0 < triangleDet (T.corner j) (T.corner i) (T.corner k) := by
      rw [triangleDet_swap]; exact neg_pos.mpr hneg
    obtain ⟨q,hq,_⟩ := T.exists_unique_left_triangle M hB hM hsub hcompat hmax j i hij.symm
      (by rwa [closedSegment_symm]) ⟨k,hpos⟩
    exact ⟨(j,i,q),T.mem_orientedFaces.mpr ⟨hq.1,by rwa [closedSegment_symm],hq.2⟩,
      he.trans (closedSegment_symm _ _)⟩
  · obtain ⟨q,hq,_⟩ := T.exists_unique_left_triangle M hB hM hsub hcompat hmax i j hij hsel ⟨k,hpos⟩
    exact ⟨(i,j,q),T.mem_orientedFaces.mpr ⟨hq.1,hsel,hq.2⟩,he⟩

/-- Actual selected mesh segments have a linear cardinal bound,
using an injection into oriented empty faces. This deliberately
uses a conservative bound instead of exact Euler identities. -/
theorem selectedSegments_card_le (M : Set (Set Point))
    (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner) :
    hM.toFinset.card ≤ 6*Fintype.card (Corner (V := V)) := by
  classical
  letI : Fintype M := hM.fintype
  let f : M → ↥(T.orientedFaces M) := fun s =>
    ⟨(T.selected_segment_has_oriented_face M hB hM hsub hcompat hmax s).choose,
      (T.selected_segment_has_oriented_face M hB hM hsub hcompat hmax s).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro s t he
    apply Subtype.ext
    have hs := (T.selected_segment_has_oriented_face M hB hM hsub hcompat hmax s).choose_spec.2
    have ht := (T.selected_segment_has_oriented_face M hB hM hsub hcompat hmax t).choose_spec.2
    have hh := congrArg Subtype.val he
    change (T.selected_segment_has_oriented_face M hB hM hsub hcompat hmax s).choose =
      (T.selected_segment_has_oriented_face M hB hM hsub hcompat hmax t).choose at hh
    exact hs.trans ((congrArg (fun p : Triple (V := V) => closedSegment (T.corner p.1) (T.corner p.2.1)) hh).trans ht.symm)
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe] at hc
  have he : Fintype.card M = hM.toFinset.card := by
    exact hM.card_toFinset.symm
  rw [he] at hc
  exact hc.trans (T.orientedFaces_card_le M)

end GenericTriangleSystem
end PSS.Topology
