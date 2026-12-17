module

public import PSS.Topology.ActualTrianglePassageFamily
public import PSS.Topology.ActualTrianglePassageOrders
public import PSS.Topology.TriangleSidePairChart
public import PSS.Topology.OrderedGapSeparation
public import PSS.Topology.MeshSideEventFamilies

@[expose] public section

set_option maxHeartbeats 600000

noncomputable section
namespace PSS.Topology

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)

theorem meshSideEvent_cast_edge
    (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (X : FiniteCutDrawing G (meshCuts M)) (s t : M) (d : Fin 2)
    (hst : s = t) (x : T.MeshSideEvent M hsub X s d) :
    (Eq.mp (congrArg (fun z : M => T.MeshSideEvent M hsub X z d) hst) x).1 = x.1 := by
  cases hst
  rfl

theorem meshSideEvent_cast_edgeParam
    (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (X : FiniteCutDrawing G (meshCuts M)) (s t : M) (d : Fin 2)
    (hst : s = t) (x : T.MeshSideEvent M hsub X s d) :
    (Eq.mp (congrArg (fun z : M => T.MeshSideEvent M hsub X z d) hst) x).2.edgeParam =
      x.2.edgeParam := by
  cases hst
  rfl

theorem meshSideEvent_cast_point
    (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (X : FiniteCutDrawing G (meshCuts M)) (s t : M) (d : Fin 2)
    (hst : s = t) (x : T.MeshSideEvent M hsub X s d) :
    (Eq.mp (congrArg (fun z : M => T.MeshSideEvent M hsub X z d) hst) x).2.point =
      x.2.point := by
  cases hst
  rfl


/-- Build the actual finite family of triangle passages from the consecutive
gaps of the normalized mesh traversal.  The selected face and ordered pair
of sides are fixed by the subtype `TriangleGapIndex`. -/
noncomputable def actualTrianglePassageFamily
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
    (r s : Fin 3) (hrs : r ≠ s) :
    TrianglePassageFamily
      (T.corner (faceSidePairChart p r s).1)
      (T.corner (faceSidePairChart p r s).2.1)
      (T.corner (faceSidePairChart p r s).2.2)
      (T.faceSidePairChart_det_ne p hp r s hrs)
      X.val (T.TriangleGapIndex M hB hM hsub hcompat hmax X hr hv hg hF W p r s) := by
  classical
  let q := faceSidePairChart p r s
  let A := T.corner q.1
  let B := T.corner q.2.1
  let C' := T.corner q.2.2
  let hd := T.faceSidePairChart_det_ne p hp r s hrs
  let side : M := ⟨T.faceSide p r, T.faceSide_mem hp r⟩
  have hpair := T.faceSidePairChart_sides p hp r s hrs
  have hopen := T.faceSidePairChart_open_eq p hp r s hrs
  have hdet : triangleDet A B C' ≠ 0 := hd
  let gapData : ∀ g : T.TriangleGapIndex M hB hM hsub hcompat hmax X hr hv hg hF W p r s,
      T.ActualGapSideEvents M hsub X g.1.1 (W g.1.1) g.1.2 :=
    fun g => T.actualGapData M hB hM hsub hcompat hmax X hr hv hg hF W g.1
  refine
    { edge := fun g => g.1.1
      startParam := fun g => (W g.1.1).param g.1.2.castSucc
      finishParam := fun g => (W g.1.1).param g.1.2.succ
      start_pos := ?_
      start_lt_finish := ?_
      finish_lt_one := ?_
      start_mem := ?_
      finish_mem := ?_
      start_ne_A := ?_
      start_ne_C := ?_
      finish_ne_A := ?_
      finish_ne_B := ?_
      inside := ?_
      leftCoordinate_injective := ?_
      rightCoordinate_injective := ?_
      disjoint_intervals_same_edge := ?_ }
  · intro g
    exact (W g.1.1).hit g.1.2.castSucc |>.1.1
  · intro g
    exact (W g.1.1).param.strictMono (Fin.castSucc_lt_succ (i := g.1.2))
  · intro g
    exact (W g.1.1).hit g.1.2.succ |>.1.2
  · intro g
    let Q := gapData g
    have hQ : Q.face = p ∧ Q.entrySide = r ∧ Q.exitSide = s := g.property
    have hmem := Q.entryPoint_mem
    rw [hQ.1, hQ.2.1] at hmem
    rw [hpair.1] at hmem
    exact hmem
  · intro g
    let Q := gapData g
    have hQ : Q.face = p ∧ Q.entrySide = r ∧ Q.exitSide = s := g.property
    have hmem := Q.exitPoint_mem
    rw [hQ.1, hQ.2.2] at hmem
    rw [hpair.2] at hmem
    exact hmem
  · intro g
    let Q := gapData g
    have hQ : Q.face = p ∧ Q.entrySide = r ∧ Q.exitSide = s := g.property
    have hno := T.normalized_corner_avoid M hB hsub hv hg hF g.1.1 _
      (interiorParam_mem ((W g.1.1).hit g.1.2.castSucc).1)
    intro heq
    apply hno
    exact ⟨q.1, by
      have hm := Q.entryPoint_mem
      rw [hQ.1, hQ.2.1] at hm
      have hpnt : (X.val.curve g.1.1).toFun ((W g.1.1).param g.1.2.castSucc) = A := heq
      simpa [A, q] using hpnt.symm⟩
  · intro g
    let Q := gapData g
    have hQ : Q.face = p ∧ Q.entrySide = r ∧ Q.exitSide = s := g.property
    have hno := T.normalized_corner_avoid M hB hsub hv hg hF g.1.1 _
      (interiorParam_mem ((W g.1.1).hit g.1.2.castSucc).1)
    intro heq
    apply hno
    exact ⟨q.2.2, by
      have hpnt : (X.val.curve g.1.1).toFun ((W g.1.1).param g.1.2.castSucc) = C' := heq
      simpa [C', q] using hpnt.symm⟩
  · intro g
    let Q := gapData g
    have hno := T.normalized_corner_avoid M hB hsub hv hg hF g.1.1 _
      (interiorParam_mem ((W g.1.1).hit g.1.2.succ).1)
    intro heq
    apply hno
    exact ⟨q.1, by
      have hpnt : (X.val.curve g.1.1).toFun ((W g.1.1).param g.1.2.succ) = A := heq
      simpa [A, q] using hpnt.symm⟩
  · intro g
    let Q := gapData g
    have hno := T.normalized_corner_avoid M hB hsub hv hg hF g.1.1 _
      (interiorParam_mem ((W g.1.1).hit g.1.2.succ).1)
    intro heq
    apply hno
    exact ⟨q.2.1, by
      have hpnt : (X.val.curve g.1.1).toFun ((W g.1.1).param g.1.2.succ) = B := heq
      simpa [B, q] using hpnt.symm⟩
  · intro g t ht
    have hQ : (gapData g).face = p := g.property.1
    have hi := (gapData g).inside t ht
    rw [hQ] at hi
    exact hopen.symm ▸ hi
  · intro g h hcoord
    -- The chart coordinate determines the geometric point on the common AC side.
    let Qg := gapData g
    let Qh := gapData h
    have hQg : Qg.face = p ∧ Qg.entrySide = r ∧ Qg.exitSide = s := g.property
    have hQh : Qh.face = p ∧ Qh.entrySide = r ∧ Qh.exitSide = s := h.property
    have hPg : (X.val.curve g.1.1).toFun ((W g.1.1).param g.1.2.castSucc) ∈
        closedSegment A C' := by
      have hm := Qg.entryPoint_mem
      rw [hQg.1, hQg.2.1, hpair.1] at hm
      simpa [A, C', q] using hm
    have hPh : (X.val.curve h.1.1).toFun ((W h.1.1).param h.1.2.castSucc) ∈
        closedSegment A C' := by
      have hm := Qh.entryPoint_mem
      rw [hQh.1, hQh.2.1, hpair.1] at hm
      simpa [A, C', q] using hm
    have hchart :
        triangleChart A B C' hdet
          ((X.val.curve g.1.1).toFun ((W g.1.1).param g.1.2.castSucc)) =
        triangleChart A B C' hdet
          ((X.val.curve h.1.1).toFun ((W h.1.1).param h.1.2.castSucc)) := by
      apply Prod.ext
      · exact (triangleChart_sideAC A B C' hdet hPg).1.trans
          ((triangleChart_sideAC A B C' hdet hPh).1.symm)
      · exact hcoord
    have hpoint :
        (X.val.curve g.1.1).toFun ((W g.1.1).param g.1.2.castSucc) =
        (X.val.curve h.1.1).toFun ((W h.1.1).param h.1.2.castSucc) :=
      (triangleChart A B C' hdet).injective hchart
    -- Normalize the two event witnesses to the common mesh side.
    let sg : M := ⟨T.faceSide Qg.face Qg.entrySide,
      T.faceSide_mem Qg.face_empty Qg.entrySide⟩
    let sh : M := ⟨T.faceSide Qh.face Qh.entrySide,
      T.faceSide_mem Qh.face_empty Qh.entrySide⟩
    have hsg : sg = side := by
      apply Subtype.ext
      simp [sg, side, hQg.1, hQg.2.1]
    have hsh : sh = side := by
      apply Subtype.ext
      simp [sh, side, hQh.1, hQh.2.1]
    let Eg : T.MeshSideEvent M hsub X side 0 :=
      Eq.mp (congrArg (fun z : M => T.MeshSideEvent M hsub X z 0) hsg) Qg.entryEvent
    let Eh : T.MeshSideEvent M hsub X side 0 :=
      Eq.mp (congrArg (fun z : M => T.MeshSideEvent M hsub X z 0) hsh) Qh.entryEvent
    have hEgEdge : Eg.1 = g.1.1 := by
      change (Eq.mp (congrArg (fun z : M => T.MeshSideEvent M hsub X z 0) hsg)
        Qg.entryEvent).1 = g.1.1
      calc
        _ = Qg.entryEvent.1 := T.meshSideEvent_cast_edge M hsub X sg side 0 hsg Qg.entryEvent
        _ = g.1.1 := Qg.entryEvent_edge
    have hEhEdge : Eh.1 = h.1.1 := by
      change (Eq.mp (congrArg (fun z : M => T.MeshSideEvent M hsub X z 0) hsh)
        Qh.entryEvent).1 = h.1.1
      calc
        _ = Qh.entryEvent.1 := T.meshSideEvent_cast_edge M hsub X sh side 0 hsh Qh.entryEvent
        _ = h.1.1 := Qh.entryEvent_edge
    have hparamg : Eg.2.edgeParam = (W g.1.1).param g.1.2.castSucc := by
      change (Eq.mp (congrArg (fun z : M => T.MeshSideEvent M hsub X z 0) hsg)
        Qg.entryEvent).2.edgeParam = _
      calc
        _ = Qg.entryEvent.2.edgeParam :=
          T.meshSideEvent_cast_edgeParam M hsub X sg side 0 hsg Qg.entryEvent
        _ = (W g.1.1).param g.1.2.castSucc := Qg.entryEvent_param
    have hparamh : Eh.2.edgeParam = (W h.1.1).param h.1.2.castSucc := by
      change (Eq.mp (congrArg (fun z : M => T.MeshSideEvent M hsub X z 0) hsh)
        Qh.entryEvent).2.edgeParam = _
      calc
        _ = Qh.entryEvent.2.edgeParam :=
          T.meshSideEvent_cast_edgeParam M hsub X sh side 0 hsh Qh.entryEvent
        _ = (W h.1.1).param h.1.2.castSucc := Qh.entryEvent_param
    have hpairg :
        (Qg.entryEvent.1, Qg.entryEvent.2.edgeParam) =
          (g.1.1, (W g.1.1).param g.1.2.castSucc) :=
      Prod.ext Qg.entryEvent_edge Qg.entryEvent_param
    have hpairh :
        (Qh.entryEvent.1, Qh.entryEvent.2.edgeParam) =
          (h.1.1, (W h.1.1).param h.1.2.castSucc) :=
      Prod.ext Qh.entryEvent_edge Qh.entryEvent_param
    have hcurveg :
        (X.val.curve Qg.entryEvent.1).toFun Qg.entryEvent.2.edgeParam =
        (X.val.curve g.1.1).toFun ((W g.1.1).param g.1.2.castSucc) :=
      congrArg (fun z : Edge G × ℝ => (X.val.curve z.1).toFun z.2) hpairg
    have hcurveh :
        (X.val.curve Qh.entryEvent.1).toFun Qh.entryEvent.2.edgeParam =
        (X.val.curve h.1.1).toFun ((W h.1.1).param h.1.2.castSucc) :=
      congrArg (fun z : Edge G × ℝ => (X.val.curve z.1).toFun z.2) hpairh
    have hrawPoint : Qg.entryEvent.2.point = Qh.entryEvent.2.point := by
      calc
        Qg.entryEvent.2.point =
            (X.val.curve Qg.entryEvent.1).toFun Qg.entryEvent.2.edgeParam :=
          Qg.entryEvent.2.point_eq
        _ = (X.val.curve g.1.1).toFun ((W g.1.1).param g.1.2.castSucc) := hcurveg
        _ = (X.val.curve h.1.1).toFun ((W h.1.1).param h.1.2.castSucc) := hpoint
        _ = (X.val.curve Qh.entryEvent.1).toFun Qh.entryEvent.2.edgeParam := hcurveh.symm
        _ = Qh.entryEvent.2.point := Qh.entryEvent.2.point_eq.symm
    have heventPoint : Eg.2.point = Eh.2.point :=
      (T.meshSideEvent_cast_point M hsub X sg side 0 hsg Qg.entryEvent).trans
        (hrawPoint.trans
          (T.meshSideEvent_cast_point M hsub X sh side 0 hsh Qh.entryEvent).symm)
    have hcutParam : Eg.2.cutParam = Eh.2.cutParam :=
      CutIntersectionEvent.cutParam_eq_of_point_eq Eg.2 Eh.2 heventPoint
    have hE : Eg = Eh :=
      T.meshSideEvent_coordinate_injective M hsub X hv hn side 0 hcutParam
    have hedge : g.1.1 = h.1.1 := by
      have h' := congrArg (fun z : T.MeshSideEvent M hsub X side 0 => z.1) hE
      calc
        g.1.1 = Eg.1 := hEgEdge.symm
        _ = Eh.1 := h'
        _ = h.1.1 := hEhEdge
    have hparam : (W g.1.1).param g.1.2.castSucc =
        (W h.1.1).param h.1.2.castSucc := by
      calc
        (W g.1.1).param g.1.2.castSucc = Eg.2.edgeParam := hparamg.symm
        _ = Eh.2.edgeParam := by
          have h' := congrArg (fun z : T.MeshSideEvent M hsub X side 0 => z.2.edgeParam) hE
          exact h'
        _ = (W h.1.1).param h.1.2.castSucc := hparamh
    have hval : g.1 = h.1 :=
      sigma_gap_entry_injective (fun e => (W e).m) (fun e => (W e).param)
        (Prod.ext hedge hparam)
    exact Subtype.ext hval
  · intro g h hcoord
    -- The same argument on the AB side, now using the first chart coordinate.
    let Qg := gapData g
    let Qh := gapData h
    have hQg : Qg.face = p ∧ Qg.entrySide = r ∧ Qg.exitSide = s := g.property
    have hQh : Qh.face = p ∧ Qh.entrySide = r ∧ Qh.exitSide = s := h.property
    have hPg : (X.val.curve g.1.1).toFun ((W g.1.1).param g.1.2.succ) ∈
        closedSegment A B := by
      have hm := Qg.exitPoint_mem
      rw [hQg.1, hQg.2.2, hpair.2] at hm
      simpa [A, B, q] using hm
    have hPh : (X.val.curve h.1.1).toFun ((W h.1.1).param h.1.2.succ) ∈
        closedSegment A B := by
      have hm := Qh.exitPoint_mem
      rw [hQh.1, hQh.2.2, hpair.2] at hm
      simpa [A, B, q] using hm
    have hchart :
        triangleChart A B C' hdet
          ((X.val.curve g.1.1).toFun ((W g.1.1).param g.1.2.succ)) =
        triangleChart A B C' hdet
          ((X.val.curve h.1.1).toFun ((W h.1.1).param h.1.2.succ)) := by
      apply Prod.ext
      · exact hcoord
      · exact (triangleChart_sideAB A B C' hdet hPg).1.trans
          ((triangleChart_sideAB A B C' hdet hPh).1.symm)
    have hpoint :
        (X.val.curve g.1.1).toFun ((W g.1.1).param g.1.2.succ) =
        (X.val.curve h.1.1).toFun ((W h.1.1).param h.1.2.succ) :=
      (triangleChart A B C' hdet).injective hchart
    let sg : M := ⟨T.faceSide Qg.face Qg.exitSide,
      T.faceSide_mem Qg.face_empty Qg.exitSide⟩
    let sh : M := ⟨T.faceSide Qh.face Qh.exitSide,
      T.faceSide_mem Qh.face_empty Qh.exitSide⟩
    let side' : M := ⟨T.faceSide p s, T.faceSide_mem hp s⟩
    have hsg : sg = side' := by
      apply Subtype.ext
      simp [sg, side', hQg.1, hQg.2.2]
    have hsh : sh = side' := by
      apply Subtype.ext
      simp [sh, side', hQh.1, hQh.2.2]
    let Eg : T.MeshSideEvent M hsub X side' 0 :=
      Eq.mp (congrArg (fun z : M => T.MeshSideEvent M hsub X z 0) hsg) Qg.exitEvent
    let Eh : T.MeshSideEvent M hsub X side' 0 :=
      Eq.mp (congrArg (fun z : M => T.MeshSideEvent M hsub X z 0) hsh) Qh.exitEvent
    have hEgEdge : Eg.1 = g.1.1 := by
      change (Eq.mp (congrArg (fun z : M => T.MeshSideEvent M hsub X z 0) hsg)
        Qg.exitEvent).1 = g.1.1
      calc
        _ = Qg.exitEvent.1 := T.meshSideEvent_cast_edge M hsub X sg side' 0 hsg Qg.exitEvent
        _ = g.1.1 := Qg.exitEvent_edge
    have hEhEdge : Eh.1 = h.1.1 := by
      change (Eq.mp (congrArg (fun z : M => T.MeshSideEvent M hsub X z 0) hsh)
        Qh.exitEvent).1 = h.1.1
      calc
        _ = Qh.exitEvent.1 := T.meshSideEvent_cast_edge M hsub X sh side' 0 hsh Qh.exitEvent
        _ = h.1.1 := Qh.exitEvent_edge
    have hparamg : Eg.2.edgeParam = (W g.1.1).param g.1.2.succ := by
      change (Eq.mp (congrArg (fun z : M => T.MeshSideEvent M hsub X z 0) hsg)
        Qg.exitEvent).2.edgeParam = _
      calc
        _ = Qg.exitEvent.2.edgeParam :=
          T.meshSideEvent_cast_edgeParam M hsub X sg side' 0 hsg Qg.exitEvent
        _ = (W g.1.1).param g.1.2.succ := Qg.exitEvent_param
    have hparamh : Eh.2.edgeParam = (W h.1.1).param h.1.2.succ := by
      change (Eq.mp (congrArg (fun z : M => T.MeshSideEvent M hsub X z 0) hsh)
        Qh.exitEvent).2.edgeParam = _
      calc
        _ = Qh.exitEvent.2.edgeParam :=
          T.meshSideEvent_cast_edgeParam M hsub X sh side' 0 hsh Qh.exitEvent
        _ = (W h.1.1).param h.1.2.succ := Qh.exitEvent_param
    have hpairg :
        (Qg.exitEvent.1, Qg.exitEvent.2.edgeParam) =
          (g.1.1, (W g.1.1).param g.1.2.succ) :=
      Prod.ext Qg.exitEvent_edge Qg.exitEvent_param
    have hpairh :
        (Qh.exitEvent.1, Qh.exitEvent.2.edgeParam) =
          (h.1.1, (W h.1.1).param h.1.2.succ) :=
      Prod.ext Qh.exitEvent_edge Qh.exitEvent_param
    have hcurveg :
        (X.val.curve Qg.exitEvent.1).toFun Qg.exitEvent.2.edgeParam =
        (X.val.curve g.1.1).toFun ((W g.1.1).param g.1.2.succ) :=
      congrArg (fun z : Edge G × ℝ => (X.val.curve z.1).toFun z.2) hpairg
    have hcurveh :
        (X.val.curve Qh.exitEvent.1).toFun Qh.exitEvent.2.edgeParam =
        (X.val.curve h.1.1).toFun ((W h.1.1).param h.1.2.succ) :=
      congrArg (fun z : Edge G × ℝ => (X.val.curve z.1).toFun z.2) hpairh
    have hrawPoint : Qg.exitEvent.2.point = Qh.exitEvent.2.point := by
      calc
        Qg.exitEvent.2.point =
            (X.val.curve Qg.exitEvent.1).toFun Qg.exitEvent.2.edgeParam :=
          Qg.exitEvent.2.point_eq
        _ = (X.val.curve g.1.1).toFun ((W g.1.1).param g.1.2.succ) := hcurveg
        _ = (X.val.curve h.1.1).toFun ((W h.1.1).param h.1.2.succ) := hpoint
        _ = (X.val.curve Qh.exitEvent.1).toFun Qh.exitEvent.2.edgeParam := hcurveh.symm
        _ = Qh.exitEvent.2.point := Qh.exitEvent.2.point_eq.symm
    have heventPoint : Eg.2.point = Eh.2.point :=
      (T.meshSideEvent_cast_point M hsub X sg side' 0 hsg Qg.exitEvent).trans
        (hrawPoint.trans
          (T.meshSideEvent_cast_point M hsub X sh side' 0 hsh Qh.exitEvent).symm)
    have hcutParam : Eg.2.cutParam = Eh.2.cutParam :=
      CutIntersectionEvent.cutParam_eq_of_point_eq Eg.2 Eh.2 heventPoint
    have hE : Eg = Eh :=
      T.meshSideEvent_coordinate_injective M hsub X hv hn side' 0 hcutParam
    have hedge : g.1.1 = h.1.1 := by
      have h' := congrArg (fun z : T.MeshSideEvent M hsub X side' 0 => z.1) hE
      calc
        g.1.1 = Eg.1 := hEgEdge.symm
        _ = Eh.1 := h'
        _ = h.1.1 := hEhEdge
    have hparam : (W g.1.1).param g.1.2.succ =
        (W h.1.1).param h.1.2.succ := by
      calc
        (W g.1.1).param g.1.2.succ = Eg.2.edgeParam := hparamg.symm
        _ = Eh.2.edgeParam := by
          have h' := congrArg (fun z : T.MeshSideEvent M hsub X side' 0 => z.2.edgeParam) hE
          exact h'
        _ = (W h.1.1).param h.1.2.succ := hparamh
    have hval : g.1 = h.1 :=
      sigma_gap_exit_injective (fun e => (W e).m) (fun e => (W e).param)
        (Prod.ext hedge hparam)
    exact Subtype.ext hval
  · intro g h hne hedge
    have hne' : g.1 ≠ h.1 := by
      intro he
      exact hne (Subtype.ext he)
    exact sigma_gap_disjoint
      (fun e => (W e).m) (fun e => (W e).param) g.1 h.1 hne' hedge


/-- The actual gap family therefore yields the required finite
two-order crossing system, with its crossing axiom discharged
by the topological wedge-crossing theorem. -/
noncomputable def actualTrianglePassageSystem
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
    (r s : Fin 3) (hrs : r ≠ s) :
    TwoOrderCrossingSystem X.val
      (T.TriangleGapIndex M hB hM hsub hcompat hmax X hr hv hg hF W p r s) :=
  (T.actualTrianglePassageFamily M hB hM hsub hcompat hmax X hr hv hg hn hF W
    p hp r s hrs).toTwoOrderCrossingSystem

end GenericTriangleSystem
end PSS.Topology
