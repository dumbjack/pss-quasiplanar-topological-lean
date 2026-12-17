module

public import PSS.Topology.ActualMeshEventOrder
public import PSS.Topology.MeshLinearResources

@[expose] public section

/- Local reconstruction of a parallel module whose original archive was not located. -/
noncomputable section
namespace PSS.Topology
variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)

structure MeshSideEndpoints {M : Set (Set Point)} (s : M) where
  i : Corner (V := V)
  j : Corner (V := V)
  ne : i ≠ j
  segment_eq : s.val = closedSegment (T.corner i) (T.corner j)

def meshSideEndpoints (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (s : M) : T.MeshSideEndpoints s := Classical.choice (by
  obtain ⟨⟨i,j,hij,he⟩,_⟩ := hsub s.property
  exact ⟨⟨i,j,hij,he⟩⟩)

def meshSideArc (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (s : M) (d : Fin 2) : Arc :=
  let a := T.meshSideEndpoints M hsub s
  if d.val = 0 then segmentArc (T.corner a.i) (T.corner a.j)
    (fun h => a.ne (T.corner_injective h))
  else segmentArc (T.corner a.j) (T.corner a.i)
    (fun h => a.ne.symm (T.corner_injective h))

theorem meshSideGeneralPosition (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (X : FiniteCutDrawing G (meshCuts M)) (hv : X.val.vertexPoint = D.vertexPoint)
    (hn : X.val.NoCoincidentCutHits (meshCuts M)) (s : M) (d : Fin 2) :
    CutGeneralPosition X.val (T.meshSideArc M hsub s d) := by
  let a := T.meshSideEndpoints M hsub s
  have ha : closedSegment (T.corner a.i) (T.corner a.j) ∈ M := a.segment_eq ▸ s.property
  by_cases hd : d.val = 0
  · simpa [meshSideArc,hd,a] using T.cutGeneralPosition_on_mesh_side M hsub X hv hn a.i a.j a.ne ha
  · have hb : closedSegment (T.corner a.j) (T.corner a.i) ∈ M := by rwa [closedSegment_symm]
    simpa [meshSideArc,hd,a] using T.cutGeneralPosition_on_mesh_side M hsub X hv hn a.j a.i a.ne.symm hb

abbrev MeshSideEvent (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (X : FiniteCutDrawing G (meshCuts M)) (s : M) (d : Fin 2) :=
  CutGeneralPosition.Event X.val (T.meshSideArc M hsub s d)

theorem meshSideEvents_finite (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (X : FiniteCutDrawing G (meshCuts M)) (hv : X.val.vertexPoint = D.vertexPoint)
    (hn : X.val.NoCoincidentCutHits (meshCuts M)) (s : M) (d : Fin 2) :
    Finite (T.MeshSideEvent M hsub X s d) :=
  (T.meshSideGeneralPosition M hsub X hv hn s d).finite_all_events

theorem meshSideEvent_coordinate_injective (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (X : FiniteCutDrawing G (meshCuts M)) (hv : X.val.vertexPoint = D.vertexPoint)
    (hn : X.val.NoCoincidentCutHits (meshCuts M)) (s : M) (d : Fin 2) :
    Function.Injective (fun x : T.MeshSideEvent M hsub X s d => x.2.cutParam) :=
  (T.meshSideGeneralPosition M hsub X hv hn s d).cut_coordinate_injective

end GenericTriangleSystem
end PSS.Topology
