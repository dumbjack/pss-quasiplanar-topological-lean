module

public import PSS.Topology.ActualSideEventTransport

@[expose] public section

noncomputable section
namespace PSS.Topology

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)

/-- The two endpoints of a genuine consecutive traversal gap, recovered as
actual mesh-side events.  This packages G59's distinct-side gap with the
side-event existence and global-index transport from G60--G62. -/
structure ActualGapSideEvents (M : Set (Set Point))
    (hsub : M ⊆ T.candidateSegments) (X : FiniteCutDrawing G (meshCuts M))
    (e : Edge G) (W : T.OrderedCutTraversal M X.val e) (i : Fin (W.m+1)) where
  face : Triple (V := V)
  face_empty : T.EmptyFace M face.1 face.2.1 face.2.2
  face_region : openTriangle (T.corner face.1) (T.corner face.2.1) (T.corner face.2.2) ⊆ T.meshRegion
  entrySide : Fin 3
  exitSide : Fin 3
  distinct_sides : T.faceSide face entrySide ≠ T.faceSide face exitSide
  entryPoint_mem : (X.val.curve e).toFun (W.param i.castSucc) ∈ T.faceSide face entrySide
  exitPoint_mem : (X.val.curve e).toFun (W.param i.succ) ∈ T.faceSide face exitSide
  inside : ∀ u ∈ Set.Ioo (W.param i.castSucc) (W.param i.succ),
    (X.val.curve e).toFun u ∈ openTriangle (T.corner face.1) (T.corner face.2.1) (T.corner face.2.2)
  entryEvent : T.MeshSideEvent M hsub X ⟨T.faceSide face entrySide, T.faceSide_mem face_empty entrySide⟩ 0
  exitEvent : T.MeshSideEvent M hsub X ⟨T.faceSide face exitSide, T.faceSide_mem face_empty exitSide⟩ 0
  entryEvent_edge : entryEvent.1 = e
  exitEvent_edge : exitEvent.1 = e
  entryEvent_param : entryEvent.2.edgeParam = W.param i.castSucc
  exitEvent_param : exitEvent.2.edgeParam = W.param i.succ

/-- Construct the endpoint events of every actual traversal gap. -/
noncomputable def actualGapSideEvents
    (M : Set (Set Point)) (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner)
    (X : FiniteCutDrawing G (meshCuts M))
    (hr : ∀ q : T.MeshTriangleSide M,
      IsEmpty (SideReturn X.val (closedSegment (T.corner q.i) (T.corner q.j))
        (openTriangle (T.corner q.i) (T.corner q.j) (T.corner q.k))))
    (hv : X.val.vertexPoint = D.vertexPoint)
    (hg : X.val.CutGermSubset D (meshCuts M)) (hF : D.chainVertices C ⊆ F)
    (e : Edge G) (W : T.OrderedCutTraversal M X.val e) (i : Fin (W.m+1)) :
    T.ActualGapSideEvents M hsub X e W i := by
  have hgap := GenericTriangleSystem.OrderedCutTraversal.gap_distinct_sides
    T W hB hM hsub hcompat hmax hr i
  let p := Classical.choose hgap
  have hp_all := Classical.choose_spec hgap
  have hp : T.EmptyFace M p.1 p.2.1 p.2.2 := hp_all.1
  have hreg := hp_all.2.1
  let r := Classical.choose hp_all.2.2
  have hs_exists := Classical.choose_spec hp_all.2.2
  let s := Classical.choose hs_exists
  have hside := Classical.choose_spec hs_exists
  have hrs := hside.1
  have hstart := hside.2.1
  have hfinish := hside.2.2.1
  have hinside := hside.2.2.2
  let startSide : M := ⟨T.faceSide p r, T.faceSide_mem hp r⟩
  let finishSide : M := ⟨T.faceSide p s, T.faceSide_mem hp s⟩
  have hstartNoCorner := T.normalized_corner_avoid M hB hsub hv hg hF e _
    (interiorParam_mem (W.hit i.castSucc).1)
  have hfinishNoCorner := T.normalized_corner_avoid M hB hsub hv hg hF e _
    (interiorParam_mem (W.hit i.succ).1)
  have hstartExists := T.exists_unique_meshSideEvent M hsub X startSide 0 e
    (W.param i.castSucc) (W.hit i.castSucc).1 hstart hstartNoCorner
  have hfinishExists := T.exists_unique_meshSideEvent M hsub X finishSide 0 e
    (W.param i.succ) (W.hit i.succ).1 hfinish hfinishNoCorner
  let startEventCut := Classical.choose hstartExists
  let finishEventCut := Classical.choose hfinishExists
  have hstartEventCut : startEventCut.edgeParam = W.param i.castSucc :=
    (Classical.choose_spec hstartExists).1
  have hfinishEventCut : finishEventCut.edgeParam = W.param i.succ :=
    (Classical.choose_spec hfinishExists).1
  refine ⟨p, hp, hreg, r, s, hrs, hstart, hfinish, hinside,
    ⟨e, startEventCut⟩, ⟨e, finishEventCut⟩, rfl, rfl, hstartEventCut, hfinishEventCut⟩

/-- G62's unique global traversal index for the entry side event is exactly
`i.castSucc`, the left endpoint of this gap. -/
theorem actualGapSideEvents_entry_global_index
    (M : Set (Set Point)) (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner)
    (X : FiniteCutDrawing G (meshCuts M))
    (hr : ∀ q : T.MeshTriangleSide M,
      IsEmpty (SideReturn X.val (closedSegment (T.corner q.i) (T.corner q.j))
        (openTriangle (T.corner q.i) (T.corner q.j) (T.corner q.k))))
    (hv : X.val.vertexPoint = D.vertexPoint)
    (hg : X.val.CutGermSubset D (meshCuts M)) (hF : D.chainVertices C ⊆ F)
    (e : Edge G) (W : T.OrderedCutTraversal M X.val e) (i : Fin (W.m+1)) :
    ∃! j : Fin (W.m+2), W.param j =
      (T.actualGapSideEvents M hB hM hsub hcompat hmax X hr hv hg hF e W i).entryEvent.2.edgeParam := by
  let P := T.actualGapSideEvents M hB hM hsub hcompat hmax X hr hv hg hF e W i
  have hidx : ∃! j : Fin (W.m+2), W.param j = P.entryEvent.2.edgeParam := by
    cases P.entryEvent_edge
    exact GenericTriangleSystem.OrderedCutTraversal.index_of_side_event T hsub X W
      ⟨T.faceSide P.face P.entrySide, T.faceSide_mem P.face_empty P.entrySide⟩ 0 P.entryEvent.2
  rcases hidx with ⟨j, hj, hjUnique⟩
  have hjEq : j = i.castSucc := W.param.injective (hj.trans P.entryEvent_param)
  refine ⟨i.castSucc, P.entryEvent_param.symm, ?_⟩
  intro k hk
  calc
    k = j := hjUnique k hk
    _ = i.castSucc := hjEq

/-- The exit event is similarly indexed by `i.succ`. -/
theorem actualGapSideEvents_exit_global_index
    (M : Set (Set Point)) (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner)
    (X : FiniteCutDrawing G (meshCuts M))
    (hr : ∀ q : T.MeshTriangleSide M,
      IsEmpty (SideReturn X.val (closedSegment (T.corner q.i) (T.corner q.j))
        (openTriangle (T.corner q.i) (T.corner q.j) (T.corner q.k))))
    (hv : X.val.vertexPoint = D.vertexPoint)
    (hg : X.val.CutGermSubset D (meshCuts M)) (hF : D.chainVertices C ⊆ F)
    (e : Edge G) (W : T.OrderedCutTraversal M X.val e) (i : Fin (W.m+1)) :
    ∃! j : Fin (W.m+2), W.param j =
      (T.actualGapSideEvents M hB hM hsub hcompat hmax X hr hv hg hF e W i).exitEvent.2.edgeParam := by
  let P := T.actualGapSideEvents M hB hM hsub hcompat hmax X hr hv hg hF e W i
  have hidx : ∃! j : Fin (W.m+2), W.param j = P.exitEvent.2.edgeParam := by
    cases P.exitEvent_edge
    exact GenericTriangleSystem.OrderedCutTraversal.index_of_side_event T hsub X W
      ⟨T.faceSide P.face P.exitSide, T.faceSide_mem P.face_empty P.exitSide⟩ 0 P.exitEvent.2
  rcases hidx with ⟨j, hj, hjUnique⟩
  have hjEq : j = i.succ := W.param.injective (hj.trans P.exitEvent_param)
  refine ⟨i.succ, P.exitEvent_param.symm, ?_⟩
  intro k hk
  calc
    k = j := hjUnique k hk
    _ = i.succ := hjEq

end GenericTriangleSystem
end PSS.Topology
