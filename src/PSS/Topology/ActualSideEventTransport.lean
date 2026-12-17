module

public import PSS.Topology.ActualTraversalSideEvents

@[expose] public section

noncomputable section
namespace PSS.Topology

theorem segmentArc_param (A B : Point) (hne : A ≠ B) (t : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (segmentArc A B hne).toFun t = segmentPoint A B t := by
  change (segmentPath A B).extend t = _
  rw [Path.extend_apply _ ht]
  rfl

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)

/-- Reversing a physical mesh side reverses its cut coordinate exactly. -/
theorem meshSideArc_reverse_param (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (s : M) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (T.meshSideArc M hsub s 0).toFun t = (T.meshSideArc M hsub s 1).toFun (1-t) := by
  have ht' : 1-t ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  simp only [meshSideArc,Fin.val_zero,Fin.val_one,one_ne_zero,ite_true,ite_false]
  rw [segmentArc_param _ _ _ _ ht, segmentArc_param _ _ _ _ ht']
  exact segmentPoint_reverse_parameter _ _ _

/-- Every side-local event has a unique index in the actual global traversal. -/
theorem OrderedCutTraversal.index_of_side_event {M : Set (Set Point)}
    (hsub : M ⊆ T.candidateSegments) (X : FiniteCutDrawing G (meshCuts M))
    {e : Edge G} (W : T.OrderedCutTraversal M X.val e) (s : M) (d : Fin 2)
    (x : CutIntersectionEvent (T.meshSideArc M hsub s d) (X.val.curve e)) :
    ∃! i : Fin (W.m+2), W.param i = x.edgeParam := by
  have hm : (X.val.curve e).toFun x.edgeParam ∈ (T.meshSideArc M hsub s d).closedTrace :=
    ⟨x.cutParam,interiorParam_mem x.cutParam_interior,x.point_eq⟩
  rw [T.meshSideArc_trace M hsub s d] at hm
  have hhit : x.edgeParam ∈ (X.val.curve e).cutHitParams (meshCuts M) :=
    ⟨x.edgeParam_interior,Set.mem_iUnion.mpr ⟨s,hm⟩⟩
  obtain ⟨i,hi⟩ : x.edgeParam ∈ Set.range W.param := W.complete.symm ▸ hhit
  exact ⟨i,hi,fun j hj => W.param.injective (hj.trans hi.symm)⟩

/-- The two directions of a physical side carry exactly the same events. -/
def reverseSideEvent (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (X : FiniteCutDrawing G (meshCuts M)) (s : M) :
    T.MeshSideEvent M hsub X s 0 → T.MeshSideEvent M hsub X s 1 := fun x =>
  ⟨x.1,⟨1-x.2.cutParam,x.2.edgeParam,
    ⟨by linarith [x.2.cutParam_interior.2],by linarith [x.2.cutParam_interior.1]⟩,
    x.2.edgeParam_interior,
    (T.meshSideArc_reverse_param M hsub s x.2.cutParam
      (interiorParam_mem x.2.cutParam_interior)).symm.trans x.2.point_eq⟩⟩

def forwardSideEvent (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (X : FiniteCutDrawing G (meshCuts M)) (s : M) :
    T.MeshSideEvent M hsub X s 1 → T.MeshSideEvent M hsub X s 0 := fun x =>
  ⟨x.1,⟨1-x.2.cutParam,x.2.edgeParam,
    ⟨by linarith [x.2.cutParam_interior.2],by linarith [x.2.cutParam_interior.1]⟩,
    x.2.edgeParam_interior,by
      have ht : 1-x.2.cutParam ∈ Set.Icc (0:ℝ) 1 :=
        ⟨by linarith [x.2.cutParam_interior.2],by linarith [x.2.cutParam_interior.1]⟩
      rw [T.meshSideArc_reverse_param M hsub s (1-x.2.cutParam) ht]
      convert x.2.point_eq using 2 <;> ring⟩⟩

def sideEventReversalEquiv (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (X : FiniteCutDrawing G (meshCuts M)) (s : M) :
    T.MeshSideEvent M hsub X s 0 ≃ T.MeshSideEvent M hsub X s 1 where
  toFun := T.reverseSideEvent M hsub X s
  invFun := T.forwardSideEvent M hsub X s
  left_inv := by
    rintro ⟨e,x⟩
    cases x
    simp [reverseSideEvent,forwardSideEvent,sub_sub_cancel]
  right_inv := by
    rintro ⟨e,x⟩
    cases x
    simp [reverseSideEvent,forwardSideEvent,sub_sub_cancel]

theorem sideEventReversal_edge (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (X : FiniteCutDrawing G (meshCuts M)) (s : M) (x : T.MeshSideEvent M hsub X s 0) :
    (T.sideEventReversalEquiv M hsub X s x).1 = x.1 := rfl

theorem sideEventReversal_edgeParam (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (X : FiniteCutDrawing G (meshCuts M)) (s : M) (x : T.MeshSideEvent M hsub X s 0) :
    (T.sideEventReversalEquiv M hsub X s x).2.edgeParam = x.2.edgeParam := rfl

theorem sideEventReversal_reverses_order (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (X : FiniteCutDrawing G (meshCuts M)) (s : M) (x y : T.MeshSideEvent M hsub X s 0) :
    (T.sideEventReversalEquiv M hsub X s x).2.cutParam <
      (T.sideEventReversalEquiv M hsub X s y).2.cutParam ↔ y.2.cutParam < x.2.cutParam := by
  change 1-x.2.cutParam < 1-y.2.cutParam ↔ _
  constructor <;> intro h <;> linarith

end GenericTriangleSystem
end PSS.Topology
