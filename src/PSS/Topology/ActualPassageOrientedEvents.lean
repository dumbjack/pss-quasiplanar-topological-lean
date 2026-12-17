module

public import PSS.Topology.ActualPassageCommonSubset

@[expose] public section

set_option maxHeartbeats 600000

noncomputable section
namespace PSS.Topology
namespace GenericTriangleSystem

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
variable (T : GenericTriangleSystem D C F)

abbrev ActualPassageEntryEventDir
    (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (X : FiniteCutDrawing G (meshCuts M)) (p : Triple (V := V))
    (hp : T.EmptyFace M p.1 p.2.1 p.2.2) (r : Fin 3) (d : Fin 2) :=
  T.MeshSideEvent M hsub X ⟨T.faceSide p r, T.faceSide_mem hp r⟩ d

abbrev ActualPassageExitEventDir
    (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (X : FiniteCutDrawing G (meshCuts M)) (p : Triple (V := V))
    (hp : T.EmptyFace M p.1 p.2.1 p.2.2) (s : Fin 3) (d : Fin 2) :=
  T.MeshSideEvent M hsub X ⟨T.faceSide p s, T.faceSide_mem hp s⟩ d

/-- Reindex an actual entry event to either orientation of its physical
mesh side. Reversing the side changes only the cut coordinate, not the
graph edge or its traversal parameter. -/
noncomputable def actualPassageEntryEventDir
    (M : Set (Set Point)) (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner)
    (X : FiniteCutDrawing G (meshCuts M))
    (hr : ∀ q : T.MeshTriangleSide M,
      IsEmpty (SideReturn X.val (closedSegment (T.corner q.i) (T.corner q.j))
        (openTriangle (T.corner q.i) (T.corner q.j) (T.corner q.k))))
    (hv : X.val.vertexPoint = D.vertexPoint)
    (hg : X.val.CutGermSubset D (meshCuts M))
    (hF : D.chainVertices C ⊆ F)
    (W : ∀ e : Edge G, T.OrderedCutTraversal M X.val e)
    (p : Triple (V := V)) (hp : T.EmptyFace M p.1 p.2.1 p.2.2)
    (r s : Fin 3) (hrs : r ≠ s) (d : Fin 2)
    (g : T.ActualPassageGapIndex M hB hM hsub hcompat hmax X hr hv hg hF W p r s) :
    T.ActualPassageEntryEventDir M hsub X p hp r d := by
  cases d using Fin.cases with
  | zero =>
      exact T.actualPassageEntryEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g
  | succ j =>
      have hj : j = 0 := Fin.ext (by omega)
      subst j
      exact T.sideEventReversalEquiv M hsub X ⟨T.faceSide p r, T.faceSide_mem hp r⟩
        (T.actualPassageEntryEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g)

/-- Reindex an actual exit event to either orientation of its physical
mesh side. -/
noncomputable def actualPassageExitEventDir
    (M : Set (Set Point)) (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner)
    (X : FiniteCutDrawing G (meshCuts M))
    (hr : ∀ q : T.MeshTriangleSide M,
      IsEmpty (SideReturn X.val (closedSegment (T.corner q.i) (T.corner q.j))
        (openTriangle (T.corner q.i) (T.corner q.j) (T.corner q.k))))
    (hv : X.val.vertexPoint = D.vertexPoint)
    (hg : X.val.CutGermSubset D (meshCuts M))
    (hF : D.chainVertices C ⊆ F)
    (W : ∀ e : Edge G, T.OrderedCutTraversal M X.val e)
    (p : Triple (V := V)) (hp : T.EmptyFace M p.1 p.2.1 p.2.2)
    (r s : Fin 3) (hrs : r ≠ s) (d : Fin 2)
    (g : T.ActualPassageGapIndex M hB hM hsub hcompat hmax X hr hv hg hF W p r s) :
    T.ActualPassageExitEventDir M hsub X p hp s d := by
  cases d using Fin.cases with
  | zero =>
      exact T.actualPassageExitEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g
  | succ j =>
      have hj : j = 0 := Fin.ext (by omega)
      subst j
      exact T.sideEventReversalEquiv M hsub X ⟨T.faceSide p s, T.faceSide_mem hp s⟩
        (T.actualPassageExitEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g)

theorem actualPassageEntryEventDir_edge
    (M : Set (Set Point)) (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner)
    (X : FiniteCutDrawing G (meshCuts M))
    (hr : ∀ q : T.MeshTriangleSide M,
      IsEmpty (SideReturn X.val (closedSegment (T.corner q.i) (T.corner q.j))
        (openTriangle (T.corner q.i) (T.corner q.j) (T.corner q.k))))
    (hv : X.val.vertexPoint = D.vertexPoint)
    (hg : X.val.CutGermSubset D (meshCuts M))
    (hF : D.chainVertices C ⊆ F)
    (W : ∀ e : Edge G, T.OrderedCutTraversal M X.val e)
    (p : Triple (V := V)) (hp : T.EmptyFace M p.1 p.2.1 p.2.2)
    (r s : Fin 3) (hrs : r ≠ s) (d : Fin 2)
    (g : T.ActualPassageGapIndex M hB hM hsub hcompat hmax X hr hv hg hF W p r s) :
    (T.actualPassageEntryEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d g).1 =
      g.1.1 := by
  cases d using Fin.cases with
  | zero =>
      exact T.actualPassageEntryEvent_edge M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g
  | succ j =>
      have hj : j = 0 := Fin.ext (by omega)
      subst j
      calc
        (T.sideEventReversalEquiv M hsub X ⟨T.faceSide p r, T.faceSide_mem hp r⟩
          (T.actualPassageEntryEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g)).1
            = (T.actualPassageEntryEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g).1 :=
              T.sideEventReversal_edge M hsub X ⟨T.faceSide p r, T.faceSide_mem hp r⟩ _
        _ = g.1.1 :=
          T.actualPassageEntryEvent_edge M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g

theorem actualPassageEntryEventDir_param
    (M : Set (Set Point)) (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner)
    (X : FiniteCutDrawing G (meshCuts M))
    (hr : ∀ q : T.MeshTriangleSide M,
      IsEmpty (SideReturn X.val (closedSegment (T.corner q.i) (T.corner q.j))
        (openTriangle (T.corner q.i) (T.corner q.j) (T.corner q.k))))
    (hv : X.val.vertexPoint = D.vertexPoint)
    (hg : X.val.CutGermSubset D (meshCuts M))
    (hF : D.chainVertices C ⊆ F)
    (W : ∀ e : Edge G, T.OrderedCutTraversal M X.val e)
    (p : Triple (V := V)) (hp : T.EmptyFace M p.1 p.2.1 p.2.2)
    (r s : Fin 3) (hrs : r ≠ s) (d : Fin 2)
    (g : T.ActualPassageGapIndex M hB hM hsub hcompat hmax X hr hv hg hF W p r s) :
    (T.actualPassageEntryEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d g).2.edgeParam
      = (W g.1.1).param g.1.2.castSucc := by
  cases d using Fin.cases with
  | zero =>
      exact T.actualPassageEntryEvent_param M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g
  | succ j =>
      have hj : j = 0 := Fin.ext (by omega)
      subst j
      calc
        (T.sideEventReversalEquiv M hsub X ⟨T.faceSide p r, T.faceSide_mem hp r⟩
          (T.actualPassageEntryEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g)).2.edgeParam
            = (T.actualPassageEntryEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g).2.edgeParam :=
              T.sideEventReversal_edgeParam M hsub X ⟨T.faceSide p r, T.faceSide_mem hp r⟩ _
        _ = (W g.1.1).param g.1.2.castSucc :=
          T.actualPassageEntryEvent_param M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g

theorem actualPassageExitEventDir_edge
    (M : Set (Set Point)) (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner)
    (X : FiniteCutDrawing G (meshCuts M))
    (hr : ∀ q : T.MeshTriangleSide M,
      IsEmpty (SideReturn X.val (closedSegment (T.corner q.i) (T.corner q.j))
        (openTriangle (T.corner q.i) (T.corner q.j) (T.corner q.k))))
    (hv : X.val.vertexPoint = D.vertexPoint)
    (hg : X.val.CutGermSubset D (meshCuts M))
    (hF : D.chainVertices C ⊆ F)
    (W : ∀ e : Edge G, T.OrderedCutTraversal M X.val e)
    (p : Triple (V := V)) (hp : T.EmptyFace M p.1 p.2.1 p.2.2)
    (r s : Fin 3) (hrs : r ≠ s) (d : Fin 2)
    (g : T.ActualPassageGapIndex M hB hM hsub hcompat hmax X hr hv hg hF W p r s) :
    (T.actualPassageExitEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d g).1 =
      g.1.1 := by
  cases d using Fin.cases with
  | zero =>
      exact T.actualPassageExitEvent_edge M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g
  | succ j =>
      have hj : j = 0 := Fin.ext (by omega)
      subst j
      calc
        (T.sideEventReversalEquiv M hsub X ⟨T.faceSide p s, T.faceSide_mem hp s⟩
          (T.actualPassageExitEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g)).1
            = (T.actualPassageExitEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g).1 :=
              T.sideEventReversal_edge M hsub X ⟨T.faceSide p s, T.faceSide_mem hp s⟩ _
        _ = g.1.1 :=
          T.actualPassageExitEvent_edge M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g

theorem actualPassageExitEventDir_param
    (M : Set (Set Point)) (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner)
    (X : FiniteCutDrawing G (meshCuts M))
    (hr : ∀ q : T.MeshTriangleSide M,
      IsEmpty (SideReturn X.val (closedSegment (T.corner q.i) (T.corner q.j))
        (openTriangle (T.corner q.i) (T.corner q.j) (T.corner q.k))))
    (hv : X.val.vertexPoint = D.vertexPoint)
    (hg : X.val.CutGermSubset D (meshCuts M))
    (hF : D.chainVertices C ⊆ F)
    (W : ∀ e : Edge G, T.OrderedCutTraversal M X.val e)
    (p : Triple (V := V)) (hp : T.EmptyFace M p.1 p.2.1 p.2.2)
    (r s : Fin 3) (hrs : r ≠ s) (d : Fin 2)
    (g : T.ActualPassageGapIndex M hB hM hsub hcompat hmax X hr hv hg hF W p r s) :
    (T.actualPassageExitEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d g).2.edgeParam
      = (W g.1.1).param g.1.2.succ := by
  cases d using Fin.cases with
  | zero =>
      exact T.actualPassageExitEvent_param M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g
  | succ j =>
      have hj : j = 0 := Fin.ext (by omega)
      subst j
      calc
        (T.sideEventReversalEquiv M hsub X ⟨T.faceSide p s, T.faceSide_mem hp s⟩
          (T.actualPassageExitEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g)).2.edgeParam
            = (T.actualPassageExitEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g).2.edgeParam :=
              T.sideEventReversal_edgeParam M hsub X ⟨T.faceSide p s, T.faceSide_mem hp s⟩ _
        _ = (W g.1.1).param g.1.2.succ :=
          T.actualPassageExitEvent_param M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g

theorem actualPassageEntryEventDir_injective
    (M : Set (Set Point)) (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner)
    (X : FiniteCutDrawing G (meshCuts M))
    (hr : ∀ q : T.MeshTriangleSide M,
      IsEmpty (SideReturn X.val (closedSegment (T.corner q.i) (T.corner q.j))
        (openTriangle (T.corner q.i) (T.corner q.j) (T.corner q.k))))
    (hv : X.val.vertexPoint = D.vertexPoint)
    (hg : X.val.CutGermSubset D (meshCuts M))
    (hF : D.chainVertices C ⊆ F)
    (W : ∀ e : Edge G, T.OrderedCutTraversal M X.val e)
    (p : Triple (V := V)) (hp : T.EmptyFace M p.1 p.2.1 p.2.2)
    (r s : Fin 3) (hrs : r ≠ s) (d : Fin 2) :
    Function.Injective (T.actualPassageEntryEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d) := by
  intro g h he
  have hedge : g.1.1 = h.1.1 := by
    calc
      g.1.1 = (T.actualPassageEntryEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d g).1 :=
        (T.actualPassageEntryEventDir_edge M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d g).symm
      _ = (T.actualPassageEntryEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d h).1 :=
        congrArg (fun z : T.ActualPassageEntryEventDir M hsub X p hp r d => z.1) he
      _ = h.1.1 :=
        T.actualPassageEntryEventDir_edge M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d h
  have hparam :
      (W g.1.1).param g.1.2.castSucc = (W h.1.1).param h.1.2.castSucc := by
    calc
      (W g.1.1).param g.1.2.castSucc =
          (T.actualPassageEntryEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d g).2.edgeParam :=
        (T.actualPassageEntryEventDir_param M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d g).symm
      _ = (T.actualPassageEntryEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d h).2.edgeParam :=
        congrArg (fun z : T.ActualPassageEntryEventDir M hsub X p hp r d => z.2.edgeParam) he
      _ = (W h.1.1).param h.1.2.castSucc :=
        T.actualPassageEntryEventDir_param M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d h
  have hval : g.1 = h.1 :=
    sigma_gap_entry_injective (fun e => (W e).m) (fun e => (W e).param) (Prod.ext hedge hparam)
  exact Subtype.ext hval

theorem actualPassageExitEventDir_injective
    (M : Set (Set Point)) (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner)
    (X : FiniteCutDrawing G (meshCuts M))
    (hr : ∀ q : T.MeshTriangleSide M,
      IsEmpty (SideReturn X.val (closedSegment (T.corner q.i) (T.corner q.j))
        (openTriangle (T.corner q.i) (T.corner q.j) (T.corner q.k))))
    (hv : X.val.vertexPoint = D.vertexPoint)
    (hg : X.val.CutGermSubset D (meshCuts M))
    (hF : D.chainVertices C ⊆ F)
    (W : ∀ e : Edge G, T.OrderedCutTraversal M X.val e)
    (p : Triple (V := V)) (hp : T.EmptyFace M p.1 p.2.1 p.2.2)
    (r s : Fin 3) (hrs : r ≠ s) (d : Fin 2) :
    Function.Injective (T.actualPassageExitEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d) := by
  intro g h he
  have hedge : g.1.1 = h.1.1 := by
    calc
      g.1.1 = (T.actualPassageExitEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d g).1 :=
        (T.actualPassageExitEventDir_edge M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d g).symm
      _ = (T.actualPassageExitEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d h).1 :=
        congrArg (fun z : T.ActualPassageExitEventDir M hsub X p hp s d => z.1) he
      _ = h.1.1 :=
        T.actualPassageExitEventDir_edge M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d h
  have hparam :
      (W g.1.1).param g.1.2.succ = (W h.1.1).param h.1.2.succ := by
    calc
      (W g.1.1).param g.1.2.succ =
          (T.actualPassageExitEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d g).2.edgeParam :=
        (T.actualPassageExitEventDir_param M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d g).symm
      _ = (T.actualPassageExitEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d h).2.edgeParam :=
        congrArg (fun z : T.ActualPassageExitEventDir M hsub X p hp s d => z.2.edgeParam) he
      _ = (W h.1.1).param h.1.2.succ :=
        T.actualPassageExitEventDir_param M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d h
  have hval : g.1 = h.1 :=
    sigma_gap_exit_injective (fun e => (W e).m) (fun e => (W e).param) (Prod.ext hedge hparam)
  exact Subtype.ext hval

theorem actualPassageEventsDir_same_edge
    (M : Set (Set Point)) (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner)
    (X : FiniteCutDrawing G (meshCuts M))
    (hr : ∀ q : T.MeshTriangleSide M,
      IsEmpty (SideReturn X.val (closedSegment (T.corner q.i) (T.corner q.j))
        (openTriangle (T.corner q.i) (T.corner q.j) (T.corner q.k))))
    (hv : X.val.vertexPoint = D.vertexPoint)
    (hg : X.val.CutGermSubset D (meshCuts M))
    (hF : D.chainVertices C ⊆ F)
    (W : ∀ e : Edge G, T.OrderedCutTraversal M X.val e)
    (p : Triple (V := V)) (hp : T.EmptyFace M p.1 p.2.1 p.2.2)
    (r s : Fin 3) (hrs : r ≠ s) (d₁ d₂ : Fin 2)
    (g : T.ActualPassageGapIndex M hB hM hsub hcompat hmax X hr hv hg hF W p r s) :
    (T.actualPassageEntryEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₁ g).1 =
      (T.actualPassageExitEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₂ g).1 := by
  rw [T.actualPassageEntryEventDir_edge M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₁ g,
    T.actualPassageExitEventDir_edge M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₂ g]


/-- Oriented-side version of the actual `SidePairData` constructor.
The entry and exit orientations are independent; this is needed because
the same physical mesh side has two directed resources in the paper's
charging system. -/
noncomputable def actualPassageSidePairDataDir
    (M : Set (Set Point)) (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner)
    (X : FiniteCutDrawing G (meshCuts M))
    (hr : ∀ q : T.MeshTriangleSide M,
      IsEmpty (SideReturn X.val (closedSegment (T.corner q.i) (T.corner q.j))
        (openTriangle (T.corner q.i) (T.corner q.j) (T.corner q.k))))
    (hv : X.val.vertexPoint = D.vertexPoint)
    (hg : X.val.CutGermSubset D (meshCuts M))
    (hn : X.val.NoCoincidentCutHits (meshCuts M))
    (hF : D.chainVertices C ⊆ F)
    (W : ∀ e : Edge G, T.OrderedCutTraversal M X.val e)
    (p : Triple (V := V)) (hp : T.EmptyFace M p.1 p.2.1 p.2.2)
    (r s : Fin 3) (hrs : r ≠ s) (d₁ d₂ : Fin 2)
    (S : TwoOrderCrossingSystem D (T.ActualPassageEntryEventDir M hsub X p hp r d₁))
    (U : TwoOrderCrossingSystem D (T.ActualPassageExitEventDir M hsub X p hp s d₂))
    (hSEdge : ∀ x, S.edge x = x.1)
    (hUEdge : ∀ y, U.edge y = y.1)
    (hLeft : ∀ g h,
      S.leftRank (T.actualPassageEntryEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₁ g) <
        S.leftRank (T.actualPassageEntryEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₁ h) ↔
      U.leftRank (T.actualPassageExitEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₂ g) <
        U.leftRank (T.actualPassageExitEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₂ h))
    (hRight : ∀ g h,
      S.rightRank (T.actualPassageEntryEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₁ g) <
        S.rightRank (T.actualPassageEntryEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₁ h) ↔
      U.rightRank (T.actualPassageExitEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₂ g) <
        U.rightRank (T.actualPassageExitEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₂ h)) :
    SidePairData S U := by
  classical
  let γ := T.ActualPassageGapIndex M hB hM hsub hcompat hmax X hr hv hg hF W p r s
  let entry := T.actualPassageEntryEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₁
  let exit := T.actualPassageExitEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₂
  letI : Fintype γ := inferInstance
  letI : Finite (T.ActualPassageEntryEventDir M hsub X p hp r d₁) :=
    T.meshSideEvents_finite M hsub X hv hn ⟨T.faceSide p r, T.faceSide_mem hp r⟩ d₁
  letI : Fintype (T.ActualPassageEntryEventDir M hsub X p hp r d₁) := Fintype.ofFinite _
  letI : Finite (T.ActualPassageExitEventDir M hsub X p hp s d₂) :=
    T.meshSideEvents_finite M hsub X hv hn ⟨T.faceSide p s, T.faceSide_mem hp s⟩ d₂
  letI : Fintype (T.ActualPassageExitEventDir M hsub X p hp s d₂) := Fintype.ofFinite _
  exact SidePairData.ofCommonIndex S U entry exit
    (T.actualPassageEntryEventDir_injective M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₁)
    (T.actualPassageExitEventDir_injective M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₂)
    (by
      intro g
      calc
        S.edge (entry g) = (entry g).1 := hSEdge (entry g)
        _ = (exit g).1 :=
          T.actualPassageEventsDir_same_edge M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₁ d₂ g
        _ = U.edge (exit g) := (hUEdge (exit g)).symm)
    (by
      intro g h
      exact hLeft g h)
    (by
      intro g h
      exact hRight g h)

end GenericTriangleSystem
end PSS.Topology
