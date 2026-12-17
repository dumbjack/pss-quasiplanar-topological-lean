module

public import PSS.Topology.OrderedActualTraversal

@[expose] public section
noncomputable section
namespace PSS.Topology
variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)
variable {D' : Drawing G}

def faceSide (p : Triple (V := V)) (r : Fin 3) : Set Point :=
  closedSegment (T.corner (faceRotation p r).1) (T.corner (faceRotation p r).2.1)

theorem faceSide_mem {M : Set (Set Point)} {p : Triple (V := V)}
    (h : T.EmptyFace M p.1 p.2.1 p.2.2) (r : Fin 3) : T.faceSide p r ∈ M := by
  fin_cases r
  · simpa [faceSide,faceRotation] using h.2.1
  · simpa [faceSide,faceRotation,rotate] using h.2.2.2.1
  · simpa [faceSide,faceRotation,rotate,closedSegment_symm (T.corner p.2.2) (T.corner p.1)] using h.2.2.1

theorem faceBoundary_iff_side {p : Triple (V := V)} {x : Point} :
    x ∈ triangleBoundary (T.corner p.1) (T.corner p.2.1) (T.corner p.2.2) ↔
      ∃ r : Fin 3, x ∈ T.faceSide p r := by
  constructor
  · rintro ((h | h) | h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨r,h⟩
    fin_cases r
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

theorem faceRotation_empty {M : Set (Set Point)} {p : Triple (V := V)}
    (h : T.EmptyFace M p.1 p.2.1 p.2.2) (r : Fin 3) :
    T.EmptyFace M (faceRotation p r).1 (faceRotation p r).2.1 (faceRotation p r).2.2 := by
  fin_cases r
  · simpa [faceRotation] using h
  · simpa [faceRotation,rotate] using h.cyclic T
  · simpa [faceRotation,rotate] using (h.cyclic T).cyclic T

theorem faceRotation_open {M : Set (Set Point)} {p : Triple (V := V)}
    (h : T.EmptyFace M p.1 p.2.1 p.2.2) (r : Fin 3) :
    openTriangle (T.corner (faceRotation p r).1) (T.corner (faceRotation p r).2.1)
      (T.corner (faceRotation p r).2.2) =
      openTriangle (T.corner p.1) (T.corner p.2.1) (T.corner p.2.2) := by
  fin_cases r
  · rfl
  · exact (openTriangle_cyclic_of_pos h.1).symm
  · exact (openTriangle_cyclic_of_pos (h.cyclic T).1).symm.trans (openTriangle_cyclic_of_pos h.1).symm

theorem no_return_on_face_side {M : Set (Set Point)}
    {p : Triple (V := V)} (hface : T.EmptyFace M p.1 p.2.1 p.2.2)
    (hreg : openTriangle (T.corner p.1) (T.corner p.2.1) (T.corner p.2.2) ⊆ T.meshRegion)
    (hr : ∀ q : T.MeshTriangleSide M,
      IsEmpty (SideReturn D' (closedSegment (T.corner q.i) (T.corner q.j))
        (openTriangle (T.corner q.i) (T.corner q.j) (T.corner q.k))))
    (r : Fin 3) (e : Edge G) (a b : ℝ)
    (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hL : (D'.curve e).toFun a ∈ T.faceSide p r)
    (hR : (D'.curve e).toFun b ∈ T.faceSide p r)
    (hinside : ∀ t ∈ Set.Ioo a b, (D'.curve e).toFun t ∈
      openTriangle (T.corner p.1) (T.corner p.2.1) (T.corner p.2.2)) : False := by
  let u := faceRotation p r
  have hface' := T.faceRotation_empty hface r
  have hn := hface'.indices_ne T
  have hrot := T.faceRotation_open hface r
  let q : T.MeshTriangleSide M :=
    ⟨u.1,u.2.1,u.2.2,hn.1,hn.2.1,hn.2.2,T.faceSide_mem hface r,hrot.symm ▸ hreg⟩
  let J : ArcInterval := ⟨a,b,ha.le,hab,hb.le⟩
  have hL' : (D'.curve e).toFun J.lo ∈ closedSegment (T.corner q.i) (T.corner q.j) := hL
  have hR' : (D'.curve e).toFun J.hi ∈ closedSegment (T.corner q.i) (T.corner q.j) := hR
  have hI : ∀ t ∈ Set.Ioo J.lo J.hi, (D'.curve e).toFun t ∈
      openTriangle (T.corner q.i) (T.corner q.j) (T.corner q.k) := by
    intro t ht
    change (D'.curve e).toFun t ∈ openTriangle (T.corner u.1) (T.corner u.2.1) (T.corner u.2.2)
    rw [hrot]
    exact hinside t ht
  exact (hr q).false ⟨e,J,ha,hb,hL',hR',hI⟩

/-- Every consecutive pair of hits enters and leaves a genuine triangle
on distinct actual sides; the forbidden-return theorem applies to the
rotated triangle, so no abstract no-return certificate is introduced. -/
theorem OrderedCutTraversal.gap_distinct_sides {M : Set (Set Point)} {e : Edge G}
    (W : T.OrderedCutTraversal M D' e)
    (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner)
    (hr : ∀ q : T.MeshTriangleSide M,
      IsEmpty (SideReturn D' (closedSegment (T.corner q.i) (T.corner q.j))
        (openTriangle (T.corner q.i) (T.corner q.j) (T.corner q.k))))
    (i : Fin (W.m+1)) :
    ∃ p : Triple (V := V), T.EmptyFace M p.1 p.2.1 p.2.2 ∧
      openTriangle (T.corner p.1) (T.corner p.2.1) (T.corner p.2.2) ⊆ T.meshRegion ∧
      ∃ r s : Fin 3, T.faceSide p r ≠ T.faceSide p s ∧
      (D'.curve e).toFun (W.param i.castSucc) ∈ T.faceSide p r ∧
      (D'.curve e).toFun (W.param i.succ) ∈ T.faceSide p s ∧
      ∀ u ∈ Set.Ioo (W.param i.castSucc) (W.param i.succ),
        (D'.curve e).toFun u ∈ openTriangle (T.corner p.1) (T.corner p.2.1) (T.corner p.2.2) := by
  obtain ⟨a,b,c,hface,hreg,hL,hR,hopen⟩ := W.gap_face T hB hM hsub hcompat hmax i
  let p : Triple (V := V) := (a,b,c)
  obtain ⟨r,hrL⟩ := (T.faceBoundary_iff_side (p := p)).mp hL
  obtain ⟨s,hsR⟩ := (T.faceBoundary_iff_side (p := p)).mp hR
  have hn : T.faceSide p r ≠ T.faceSide p s := by
    intro he
    have hR' : (D'.curve e).toFun (W.param i.succ) ∈ T.faceSide p r := he.symm ▸ hsR
    exact T.no_return_on_face_side (D' := D') (M := M) (p := p) hface hreg hr r e
      (W.param i.castSucc) (W.param i.succ)
      (W.hit i.castSucc).1.1 (W.param.strictMono (Fin.castSucc_lt_succ (i:=i)))
      (W.hit i.succ).1.2 hrL hR' hopen
  exact ⟨p,hface,hreg,r,s,hn,hrL,hsR,hopen⟩

end GenericTriangleSystem
end PSS.Topology
