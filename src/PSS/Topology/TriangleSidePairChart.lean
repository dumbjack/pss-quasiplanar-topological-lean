module

public import PSS.Topology.ActualGapSideEvents
public import PSS.Topology.FiniteLineGenericity
public import PSS.Topology.MeshLinearResources

@[expose] public section

noncomputable section
namespace PSS.Topology

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)

def faceSideStartCorner (p : Triple (V := V)) (r : Fin 3) : Corner (V := V) :=
  (faceRotation p r).1

def faceSideFinishCorner (p : Triple (V := V)) (r : Fin 3) : Corner (V := V) :=
  (faceRotation p r).2.1

/-- Put an ordered pair of distinct sides into the AC-to-AB chart convention.
If the sides meet in the forward cyclic order, use a cyclic rotation; otherwise
reverse the last two corners of the appropriate cyclic rotation. -/
def faceSidePairChart (p : Triple (V := V)) (r s : Fin 3) : Triple (V := V) :=
  if faceSideFinishCorner p r = faceSideStartCorner p s then
    faceRotation p s
  else
    let q := faceRotation p r
    (q.1, q.2.2, q.2.1)

theorem openTriangle_swap_last (A B C : Point) :
    openTriangle A B C = openTriangle A C B := by
  unfold openTriangle
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(p.2, p.1), ⟨hp.2.1, hp.1, by linarith [hp.2.2]⟩, ?_⟩
    apply Prod.ext <;> simp [triangleCoordinatesInv] <;> ring
  · rintro ⟨p, hp, hpz⟩
    refine ⟨(p.2, p.1), ⟨hp.2.1, hp.1, by linarith [hp.2.2]⟩, ?_⟩
    calc
      triangleCoordinatesInv A B C (p.2, p.1) = triangleCoordinatesInv A C B p := by
        apply Prod.ext <;> simp [triangleCoordinatesInv] <;> ring
      _ = z := hpz

theorem faceSidePairChart_other_shared {M : Set (Set Point)} (p : Triple (V := V))
    (hface : T.EmptyFace M p.1 p.2.1 p.2.2) (r s : Fin 3)
    (hrs : r ≠ s)
    (h : faceSideFinishCorner p r ≠ faceSideStartCorner p s) :
    faceSideStartCorner p r = faceSideFinishCorner p s := by
  rcases hface.indices_ne with ⟨hAB, hBC, hAC⟩
  fin_cases r <;> fin_cases s <;>
    simp_all [faceSideStartCorner, faceSideFinishCorner, faceRotation, rotate]

theorem faceSidePairChart_sides {M : Set (Set Point)} (p : Triple (V := V))
    (hface : T.EmptyFace M p.1 p.2.1 p.2.2) (r s : Fin 3) (hrs : r ≠ s) :
    T.faceSide p r = closedSegment (T.corner (faceSidePairChart p r s).1)
      (T.corner (faceSidePairChart p r s).2.2) ∧
    T.faceSide p s = closedSegment (T.corner (faceSidePairChart p r s).1)
      (T.corner (faceSidePairChart p r s).2.1) := by
  rcases hface.indices_ne with ⟨hAB, hBC, hAC⟩
  by_cases h : faceSideFinishCorner p r = faceSideStartCorner p s
  · have hq : faceSidePairChart p r s = faceRotation p s := by simp [faceSidePairChart, h]
    rw [hq]
    constructor
    · fin_cases r <;> fin_cases s <;>
        simp_all [faceSide, faceRotation, rotate, faceSideStartCorner, faceSideFinishCorner,
          closedSegment_symm, hAB, hBC, hAC]
    · fin_cases r <;> fin_cases s <;>
        simp_all [faceSide, faceRotation, rotate, faceSideStartCorner, faceSideFinishCorner,
          closedSegment_symm, hAB, hBC, hAC]
  · have hother := T.faceSidePairChart_other_shared p hface r s hrs h
    have hq : faceSidePairChart p r s =
        ((faceRotation p r).1, (faceRotation p r).2.2, (faceRotation p r).2.1) := by
      simp [faceSidePairChart, h]
    rw [hq]
    constructor
    · fin_cases r <;> fin_cases s <;>
        simp_all [faceSide, faceRotation, rotate, faceSideStartCorner, faceSideFinishCorner,
          closedSegment_symm, hAB, hBC, hAC]
    · fin_cases r <;> fin_cases s <;>
        simp_all [faceSide, faceRotation, rotate, faceSideStartCorner, faceSideFinishCorner,
          closedSegment_symm, hAB, hBC, hAC]

theorem faceSidePairChart_open_eq {M : Set (Set Point)} (p : Triple (V := V))
    (hface : T.EmptyFace M p.1 p.2.1 p.2.2) (r s : Fin 3) (hrs : r ≠ s) :
    openTriangle (T.corner (faceSidePairChart p r s).1)
      (T.corner (faceSidePairChart p r s).2.1)
      (T.corner (faceSidePairChart p r s).2.2) =
    openTriangle (T.corner p.1) (T.corner p.2.1) (T.corner p.2.2) := by
  by_cases h : faceSideFinishCorner p r = faceSideStartCorner p s
  · have hq : faceSidePairChart p r s = faceRotation p s := by
      simp [faceSidePairChart, h]
    rw [hq]
    exact T.faceRotation_open hface s
  · have hother := T.faceSidePairChart_other_shared p hface r s hrs h
    have hq : faceSidePairChart p r s =
        ((faceRotation p r).1, (faceRotation p r).2.2, (faceRotation p r).2.1) := by
      simp [faceSidePairChart, h]
    rw [hq]
    exact (openTriangle_swap_last (T.corner (faceRotation p r).1)
      (T.corner (faceRotation p r).2.1) (T.corner (faceRotation p r).2.2)).symm.trans
        (T.faceRotation_open hface r)


theorem faceSidePairChart_det_ne {M : Set (Set Point)} (p : Triple (V := V))
    (hface : T.EmptyFace M p.1 p.2.1 p.2.2) (r s : Fin 3) (hrs : r ≠ s) :
    triangleDet (T.corner (faceSidePairChart p r s).1)
      (T.corner (faceSidePairChart p r s).2.1)
      (T.corner (faceSidePairChart p r s).2.2) ≠ 0 := by
  by_cases h : faceSideFinishCorner p r = faceSideStartCorner p s
  · simpa [faceSidePairChart, h] using (T.faceRotation_empty hface s).1.ne'
  · have hdet := (T.faceRotation_empty hface r).1.ne'
    have hswap : triangleDet (T.corner (faceRotation p r).1)
        (T.corner (faceRotation p r).2.2) (T.corner (faceRotation p r).2.1) =
        - triangleDet (T.corner (faceRotation p r).1)
          (T.corner (faceRotation p r).2.1) (T.corner (faceRotation p r).2.2) := by
      unfold triangleDet
      ring
    simpa [faceSidePairChart, h, hswap] using (neg_ne_zero.mpr hdet)


end GenericTriangleSystem
end PSS.Topology
