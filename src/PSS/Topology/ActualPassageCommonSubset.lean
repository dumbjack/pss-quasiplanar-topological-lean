import PSS.Topology.ActualTrianglePassageExtraction
import PSS.Topology.TrianglePairCharging

set_option maxHeartbeats 600000

noncomputable section
namespace PSS.Topology
namespace GenericTriangleSystem

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
variable (T : GenericTriangleSystem D C F)

private theorem meshSideEvent_cast_edge
    (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (X : FiniteCutDrawing G (meshCuts M)) (s t : M) (d : Fin 2)
    (hst : s = t) (x : T.MeshSideEvent M hsub X s d) :
    (Eq.mp (congrArg (fun z : M => T.MeshSideEvent M hsub X z d) hst) x).1 = x.1 := by
  cases hst
  rfl

private theorem meshSideEvent_cast_edgeParam
    (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (X : FiniteCutDrawing G (meshCuts M)) (s t : M) (d : Fin 2)
    (hst : s = t) (x : T.MeshSideEvent M hsub X s d) :
    (Eq.mp (congrArg (fun z : M => T.MeshSideEvent M hsub X z d) hst) x).2.edgeParam =
      x.2.edgeParam := by
  cases hst
  rfl

abbrev ActualPassageGapIndex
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
    (p : Triple (V := V)) (r s : Fin 3) :=
  T.TriangleGapIndex M hB hM hsub hcompat hmax X hr hv hg hF W p r s

abbrev ActualPassageEntryEvent
    (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (X : FiniteCutDrawing G (meshCuts M)) (p : Triple (V := V))
    (hp : T.EmptyFace M p.1 p.2.1 p.2.2) (r : Fin 3) :=
  T.MeshSideEvent M hsub X ⟨T.faceSide p r, T.faceSide_mem hp r⟩ 0

abbrev ActualPassageExitEvent
    (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (X : FiniteCutDrawing G (meshCuts M)) (p : Triple (V := V))
    (hp : T.EmptyFace M p.1 p.2.1 p.2.2) (s : Fin 3) :=
  T.MeshSideEvent M hsub X ⟨T.faceSide p s, T.faceSide_mem hp s⟩ 0

/-- The actual entry event of a fixed-face, fixed-side-pair passage.
This is the same mesh-side event recovered by `actualGapSideEvents`,
transported to the common side indexed by the fixed face and entry side. -/
noncomputable def actualPassageEntryEvent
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
    (r s : Fin 3) (hrs : r ≠ s)
    (g : T.ActualPassageGapIndex M hB hM hsub hcompat hmax X hr hv hg hF W p r s) :
    T.ActualPassageEntryEvent M hsub X p hp r := by
  classical
  let Q := T.actualGapData M hB hM hsub hcompat hmax X hr hv hg hF W g.1
  have hQ : Q.face = p ∧ Q.entrySide = r ∧ Q.exitSide = s := by
    simpa [Q] using g.property
  let side : M := ⟨T.faceSide p r, T.faceSide_mem hp r⟩
  let sg : M := ⟨T.faceSide Q.face Q.entrySide,
    T.faceSide_mem Q.face_empty Q.entrySide⟩
  have hsg : sg = side := by
    apply Subtype.ext
    simp [sg, side, hQ.1, hQ.2.1]
  exact Eq.mp (congrArg (fun z : M => T.MeshSideEvent M hsub X z 0) hsg) Q.entryEvent

/-- The actual exit event of a fixed-face, fixed-side-pair passage. -/
noncomputable def actualPassageExitEvent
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
    (r s : Fin 3) (hrs : r ≠ s)
    (g : T.ActualPassageGapIndex M hB hM hsub hcompat hmax X hr hv hg hF W p r s) :
    T.ActualPassageExitEvent M hsub X p hp s := by
  classical
  let Q := T.actualGapData M hB hM hsub hcompat hmax X hr hv hg hF W g.1
  have hQ : Q.face = p ∧ Q.entrySide = r ∧ Q.exitSide = s := by
    simpa [Q] using g.property
  let side : M := ⟨T.faceSide p s, T.faceSide_mem hp s⟩
  let sg : M := ⟨T.faceSide Q.face Q.exitSide,
    T.faceSide_mem Q.face_empty Q.exitSide⟩
  have hsg : sg = side := by
    apply Subtype.ext
    simp [sg, side, hQ.1, hQ.2.2]
  exact Eq.mp (congrArg (fun z : M => T.MeshSideEvent M hsub X z 0) hsg) Q.exitEvent

theorem actualPassageEntryEvent_edge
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
    (r s : Fin 3) (hrs : r ≠ s)
    (g : T.ActualPassageGapIndex M hB hM hsub hcompat hmax X hr hv hg hF W p r s) :
    (T.actualPassageEntryEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g).1
      = g.1.1 := by
  classical
  let Q := T.actualGapData M hB hM hsub hcompat hmax X hr hv hg hF W g.1
  have hQ : Q.face = p ∧ Q.entrySide = r ∧ Q.exitSide = s := by
    simpa [Q] using g.property
  let side : M := ⟨T.faceSide p r, T.faceSide_mem hp r⟩
  let sg : M := ⟨T.faceSide Q.face Q.entrySide,
    T.faceSide_mem Q.face_empty Q.entrySide⟩
  have hsg : sg = side := by
    apply Subtype.ext
    simp [sg, side, hQ.1, hQ.2.1]
  calc
    _ = Q.entryEvent.1 :=
      meshSideEvent_cast_edge T M hsub X sg side 0 hsg Q.entryEvent
    _ = g.1.1 := Q.entryEvent_edge

theorem actualPassageEntryEvent_param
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
    (r s : Fin 3) (hrs : r ≠ s)
    (g : T.ActualPassageGapIndex M hB hM hsub hcompat hmax X hr hv hg hF W p r s) :
    (T.actualPassageEntryEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g).2.edgeParam
      = (W g.1.1).param g.1.2.castSucc := by
  classical
  let Q := T.actualGapData M hB hM hsub hcompat hmax X hr hv hg hF W g.1
  have hQ : Q.face = p ∧ Q.entrySide = r ∧ Q.exitSide = s := by
    simpa [Q] using g.property
  let side : M := ⟨T.faceSide p r, T.faceSide_mem hp r⟩
  let sg : M := ⟨T.faceSide Q.face Q.entrySide,
    T.faceSide_mem Q.face_empty Q.entrySide⟩
  have hsg : sg = side := by
    apply Subtype.ext
    simp [sg, side, hQ.1, hQ.2.1]
  calc
    _ = Q.entryEvent.2.edgeParam :=
      meshSideEvent_cast_edgeParam T M hsub X sg side 0 hsg Q.entryEvent
    _ = (W g.1.1).param g.1.2.castSucc := Q.entryEvent_param

theorem actualPassageExitEvent_edge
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
    (r s : Fin 3) (hrs : r ≠ s)
    (g : T.ActualPassageGapIndex M hB hM hsub hcompat hmax X hr hv hg hF W p r s) :
    (T.actualPassageExitEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g).1
      = g.1.1 := by
  classical
  let Q := T.actualGapData M hB hM hsub hcompat hmax X hr hv hg hF W g.1
  have hQ : Q.face = p ∧ Q.entrySide = r ∧ Q.exitSide = s := by
    simpa [Q] using g.property
  let side : M := ⟨T.faceSide p s, T.faceSide_mem hp s⟩
  let sg : M := ⟨T.faceSide Q.face Q.exitSide,
    T.faceSide_mem Q.face_empty Q.exitSide⟩
  have hsg : sg = side := by
    apply Subtype.ext
    simp [sg, side, hQ.1, hQ.2.2]
  calc
    _ = Q.exitEvent.1 :=
      meshSideEvent_cast_edge T M hsub X sg side 0 hsg Q.exitEvent
    _ = g.1.1 := Q.exitEvent_edge

theorem actualPassageExitEvent_param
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
    (r s : Fin 3) (hrs : r ≠ s)
    (g : T.ActualPassageGapIndex M hB hM hsub hcompat hmax X hr hv hg hF W p r s) :
    (T.actualPassageExitEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g).2.edgeParam
      = (W g.1.1).param g.1.2.succ := by
  classical
  let Q := T.actualGapData M hB hM hsub hcompat hmax X hr hv hg hF W g.1
  have hQ : Q.face = p ∧ Q.entrySide = r ∧ Q.exitSide = s := by
    simpa [Q] using g.property
  let side : M := ⟨T.faceSide p s, T.faceSide_mem hp s⟩
  let sg : M := ⟨T.faceSide Q.face Q.exitSide,
    T.faceSide_mem Q.face_empty Q.exitSide⟩
  have hsg : sg = side := by
    apply Subtype.ext
    simp [sg, side, hQ.1, hQ.2.2]
  calc
    _ = Q.exitEvent.2.edgeParam :=
      meshSideEvent_cast_edgeParam T M hsub X sg side 0 hsg Q.exitEvent
    _ = (W g.1.1).param g.1.2.succ := Q.exitEvent_param

theorem actualPassageEntryEvent_injective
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
    (r s : Fin 3) (hrs : r ≠ s) :
    Function.Injective (T.actualPassageEntryEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs) := by
  intro g h he
  have hedge : g.1.1 = h.1.1 := by
    calc
      g.1.1 = (T.actualPassageEntryEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g).1 :=
        (T.actualPassageEntryEvent_edge M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g).symm
      _ = (T.actualPassageEntryEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs h).1 :=
        congrArg (fun z : T.ActualPassageEntryEvent M hsub X p hp r => z.1) he
      _ = h.1.1 :=
        T.actualPassageEntryEvent_edge M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs h
  have hparam : (W g.1.1).param g.1.2.castSucc = (W h.1.1).param h.1.2.castSucc := by
    calc
      (W g.1.1).param g.1.2.castSucc =
          (T.actualPassageEntryEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g).2.edgeParam :=
        (T.actualPassageEntryEvent_param M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g).symm
      _ = (T.actualPassageEntryEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs h).2.edgeParam :=
        congrArg (fun z : T.ActualPassageEntryEvent M hsub X p hp r => z.2.edgeParam) he
      _ = (W h.1.1).param h.1.2.castSucc :=
        T.actualPassageEntryEvent_param M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs h
  have hval : g.1 = h.1 :=
    sigma_gap_entry_injective (fun e => (W e).m) (fun e => (W e).param) (Prod.ext hedge hparam)
  exact Subtype.ext hval

theorem actualPassageExitEvent_injective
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
    (r s : Fin 3) (hrs : r ≠ s) :
    Function.Injective (T.actualPassageExitEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs) := by
  intro g h he
  have hedge : g.1.1 = h.1.1 := by
    calc
      g.1.1 = (T.actualPassageExitEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g).1 :=
        (T.actualPassageExitEvent_edge M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g).symm
      _ = (T.actualPassageExitEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs h).1 :=
        congrArg (fun z : T.ActualPassageExitEvent M hsub X p hp s => z.1) he
      _ = h.1.1 :=
        T.actualPassageExitEvent_edge M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs h
  have hparam : (W g.1.1).param g.1.2.succ = (W h.1.1).param h.1.2.succ := by
    calc
      (W g.1.1).param g.1.2.succ =
          (T.actualPassageExitEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g).2.edgeParam :=
        (T.actualPassageExitEvent_param M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g).symm
      _ = (T.actualPassageExitEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs h).2.edgeParam :=
        congrArg (fun z : T.ActualPassageExitEvent M hsub X p hp s => z.2.edgeParam) he
      _ = (W h.1.1).param h.1.2.succ :=
        T.actualPassageExitEvent_param M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs h
  have hval : g.1 = h.1 :=
    sigma_gap_exit_injective (fun e => (W e).m) (fun e => (W e).param) (Prod.ext hedge hparam)
  exact Subtype.ext hval

/-- The entry and exit event of a selected passage belong to the same
original graph edge. This is the actual common-subset correspondence
needed in the charging argument. -/
theorem actualPassageEvents_same_edge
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
    (r s : Fin 3) (hrs : r ≠ s)
    (g : T.ActualPassageGapIndex M hB hM hsub hcompat hmax X hr hv hg hF W p r s) :
    (T.actualPassageEntryEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g).1 =
      (T.actualPassageExitEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g).1 := by
  rw [T.actualPassageEntryEvent_edge M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g,
    T.actualPassageExitEvent_edge M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g]

/-- A generic construction of `SidePairData` from a common finite index.
The two event families may be different, but every index represents the
same graph edge and both orderings agree under the common indexing. -/
noncomputable def SidePairData.ofCommonIndex
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (S : TwoOrderCrossingSystem D α) (U : TwoOrderCrossingSystem D β)
    (entry : γ → α) (exit : γ → β)
    (hEntry : Function.Injective entry) (hExit : Function.Injective exit)
    (hEdge : ∀ g, S.edge (entry g) = U.edge (exit g))
    (hLeft : ∀ g h, S.leftRank (entry g) < S.leftRank (entry h) ↔
      U.leftRank (exit g) < U.leftRank (exit h))
    (hRight : ∀ g h, S.rightRank (entry g) < S.rightRank (entry h) ↔
      U.rightRank (exit g) < U.rightRank (exit h)) :
    SidePairData S U := by
  classical
  let F₀ : Finset α := Finset.univ.image entry
  let H₀ : Finset β := Finset.univ.image exit
  let eF : γ ≃ {x // x ∈ F₀} := Equiv.ofBijective
    (fun g => (⟨entry g, Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩⟩ :
      {x // x ∈ F₀}))
    ⟨(by
      intro g h he
      exact hEntry (congrArg Subtype.val he)),
     (by
      intro x
      rcases Finset.mem_image.mp x.2 with ⟨g,_,hg⟩
      exact ⟨g,Subtype.ext hg⟩)⟩
  let eH : γ ≃ {y // y ∈ H₀} := Equiv.ofBijective
    (fun g => (⟨exit g, Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩⟩ :
      {y // y ∈ H₀}))
    ⟨(by
      intro g h he
      exact hExit (congrArg Subtype.val he)),
     (by
      intro y
      rcases Finset.mem_image.mp y.2 with ⟨g,_,hg⟩
      exact ⟨g,Subtype.ext hg⟩)⟩
  refine
    { F := F₀
      H := H₀
      equiv := eF.symm.trans eH
      left_iff := ?_
      right_iff := ?_
      edge_eq := ?_ }
  · intro a b
    let g := eF.symm a
    let h := eF.symm b
    have hga : eF g = a := eF.apply_symm_apply a
    have hgb : eF h = b := eF.apply_symm_apply b
    have hvalga : entry g = a.1 := congrArg Subtype.val hga
    have hvalgb : entry h = b.1 := congrArg Subtype.val hgb
    have htransa : (eF.symm.trans eH) a = eH g := by rfl
    have htransb : (eF.symm.trans eH) b = eH h := by rfl
    change S.leftRank a.1 < S.leftRank b.1 ↔
      U.leftRank ((eF.symm.trans eH) a).1 < U.leftRank ((eF.symm.trans eH) b).1
    rw [← hvalga, ← hvalgb, htransa, htransb]
    change S.leftRank (entry g) < S.leftRank (entry h) ↔
      U.leftRank (exit g) < U.leftRank (exit h)
    exact hLeft g h
  · intro a b
    let g := eF.symm a
    let h := eF.symm b
    have hga : eF g = a := eF.apply_symm_apply a
    have hgb : eF h = b := eF.apply_symm_apply b
    have hvalga : entry g = a.1 := congrArg Subtype.val hga
    have hvalgb : entry h = b.1 := congrArg Subtype.val hgb
    have htransa : (eF.symm.trans eH) a = eH g := by rfl
    have htransb : (eF.symm.trans eH) b = eH h := by rfl
    change S.rightRank a.1 < S.rightRank b.1 ↔
      U.rightRank ((eF.symm.trans eH) a).1 < U.rightRank ((eF.symm.trans eH) b).1
    rw [← hvalga, ← hvalgb, htransa, htransb]
    change S.rightRank (entry g) < S.rightRank (entry h) ↔
      U.rightRank (exit g) < U.rightRank (exit h)
    exact hRight g h
  · intro a
    let g := eF.symm a
    have hga : eF g = a := eF.apply_symm_apply a
    have hvalga : entry g = a.1 := congrArg Subtype.val hga
    have htransa : (eF.symm.trans eH) a = eH g := by rfl
    change S.edge a.1 = U.edge ((eF.symm.trans eH) a).1
    rw [← hvalga, htransa]
    exact hEdge g


/-- Build the paper's `SidePairData` from the actual consecutive-gap
correspondence. The remaining hypotheses are exactly the two order-agreement
claims for the global left/right orders on the two oriented mesh sides. -/
noncomputable def actualPassageSidePairData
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
    (r s : Fin 3) (hrs : r ≠ s)
    (S : TwoOrderCrossingSystem D (T.ActualPassageEntryEvent M hsub X p hp r))
    (U : TwoOrderCrossingSystem D (T.ActualPassageExitEvent M hsub X p hp s))
    (hSEdge : ∀ x, S.edge x = x.1)
    (hUEdge : ∀ y, U.edge y = y.1)
    (hLeft : ∀ g h,
      S.leftRank (T.actualPassageEntryEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g) <
        S.leftRank (T.actualPassageEntryEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs h) ↔
      U.leftRank (T.actualPassageExitEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g) <
        U.leftRank (T.actualPassageExitEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs h))
    (hRight : ∀ g h,
      S.rightRank (T.actualPassageEntryEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g) <
        S.rightRank (T.actualPassageEntryEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs h) ↔
      U.rightRank (T.actualPassageExitEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g) <
        U.rightRank (T.actualPassageExitEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs h)) :
    SidePairData S U := by
  classical
  let γ := T.ActualPassageGapIndex M hB hM hsub hcompat hmax X hr hv hg hF W p r s
  let entry := T.actualPassageEntryEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs
  let exit := T.actualPassageExitEvent M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs
  letI : Fintype γ := inferInstance
  letI : Finite (T.ActualPassageEntryEvent M hsub X p hp r) :=
    T.meshSideEvents_finite M hsub X hv hn ⟨T.faceSide p r, T.faceSide_mem hp r⟩ 0
  letI : Fintype (T.ActualPassageEntryEvent M hsub X p hp r) := Fintype.ofFinite _
  letI : Finite (T.ActualPassageExitEvent M hsub X p hp s) :=
    T.meshSideEvents_finite M hsub X hv hn ⟨T.faceSide p s, T.faceSide_mem hp s⟩ 0
  letI : Fintype (T.ActualPassageExitEvent M hsub X p hp s) := Fintype.ofFinite _
  exact SidePairData.ofCommonIndex S U entry exit
    (T.actualPassageEntryEvent_injective M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs)
    (T.actualPassageExitEvent_injective M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs)
    (by
      intro g
      calc
        S.edge (entry g) = (entry g).1 := hSEdge (entry g)
        _ = (exit g).1 :=
          T.actualPassageEvents_same_edge M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs g
        _ = U.edge (exit g) := (hUEdge (exit g)).symm)
    (by
      intro g h
      exact hLeft g h)
    (by
      intro g h
      exact hRight g h)

end GenericTriangleSystem
end PSS.Topology
