module

public import PSS.Topology.CutFinitenessAndResources

@[expose] public section
/- Local reconstruction: original parallel module missing from archive.
   Only required interface and proved finite event facts are supplied. -/
noncomputable section
namespace PSS.Topology
variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
structure CutGeneralPosition (D : Drawing G) (cut : Arc) : Prop where
  discrete : ∀ e : Edge G, IsDiscrete (ClosedCutPairs cut (D.curve e))
  noCoincidentEvents : ∀ (e f : Edge G), e ≠ f →
    ∀ (x : CutIntersectionEvent cut (D.curve e)) (y : CutIntersectionEvent cut (D.curve f)),
      x.cutParam ≠ y.cutParam
namespace CutGeneralPosition
variable {D : Drawing G} {cut : Arc}
theorem finite_events (h : CutGeneralPosition D cut) (e : Edge G) :
    Finite (CutIntersectionEvent cut (D.curve e)) :=
  CutIntersectionEvent.finite_of_closed_discrete cut (D.curve e) (h.discrete e)
abbrev Event (D : Drawing G) (cut : Arc) := Σ e : Edge G, CutIntersectionEvent cut (D.curve e)
theorem finite_all_events (h : CutGeneralPosition D cut) : Finite (Event D cut) := by
  letI (e : Edge G) : Finite (CutIntersectionEvent cut (D.curve e)) := h.finite_events e
  infer_instance
theorem cut_coordinate_injective (h : CutGeneralPosition D cut) :
    Function.Injective (fun x : Event D cut => x.2.cutParam) := by
  rintro ⟨e,x⟩ ⟨f,y⟩ he
  by_cases hef : e = f
  · subst f
    change x.cutParam = y.cutParam at he
    have hxy : x.edgeParam = y.edgeParam :=
      (D.curve e).injective_on_unit (interiorParam_mem x.edgeParam_interior)
        (interiorParam_mem y.edgeParam_interior) (by rw [← x.point_eq, ← y.point_eq, he])
    have he' : x.cutParam = y.cutParam := he
    have h : x = y := by cases x; cases y; simp_all
    cases h
    rfl
  · exact False.elim (h.noCoincidentEvents e f hef x y he)
end CutGeneralPosition
end PSS.Topology
