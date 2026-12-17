module

public import PSS.Topology.ActualGapSideEvents
public import PSS.Topology.ActualTrianglePassageOrders
public import PSS.Topology.TriangleSidePairChart
public import PSS.Topology.MeshSideEventFamilies

@[expose] public section
set_option maxHeartbeats 600000

noncomputable section
namespace PSS.Topology

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)

/-- Choose the actual ordered cut traversal for every graph edge. -/
noncomputable def allOrderedTraversals
    (M : Set (Set Point)) (hB : T.boundarySegments ⊆ M)
    (hsub : M ⊆ T.candidateSegments) (X : FiniteCutDrawing G (meshCuts M))
    (hv : X.val.vertexPoint = D.vertexPoint)
    (hg : X.val.CutGermSubset D (meshCuts M)) (hF : D.chainVertices C ⊆ F) :
    ∀ e : Edge G, T.OrderedCutTraversal M X.val e := by
  classical
  intro e
  exact Classical.choice (T.exists_orderedCutTraversal M hB hsub X hv hg hF e)

/-- Finite sigma type of all consecutive gaps in all actual edge traversals. -/
abbrev AllActualGapIndices (M : Set (Set Point))
    (X : FiniteCutDrawing G (meshCuts M))
    (W : ∀ e : Edge G, T.OrderedCutTraversal M X.val e) :=
  Σ e : Edge G, Fin ((W e).m+1)

/-- The G63 actual endpoint-event package attached to one global gap index. -/
noncomputable def actualGapData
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
    (W : ∀ e : Edge G, T.OrderedCutTraversal M X.val e)
    (g : T.AllActualGapIndices M X W) :
    T.ActualGapSideEvents M hsub X g.1 (W g.1) g.2 :=
  T.actualGapSideEvents M hB hM hsub hcompat hmax X hr hv hg hF g.1 (W g.1) g.2

/-- All gaps with one fixed selected face and ordered entry/exit side pair. -/
def TriangleGapIndex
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
    (W : ∀ e : Edge G, T.OrderedCutTraversal M X.val e)
    (p : Triple (V := V)) (r s : Fin 3) :=
  {g : T.AllActualGapIndices M X W //
    let Q := T.actualGapData M hB hM hsub hcompat hmax X hr hv hg hF W g
    Q.face = p ∧ Q.entrySide = r ∧ Q.exitSide = s}

instance instFintypeAllActualGapIndices
    (M : Set (Set Point)) (X : FiniteCutDrawing G (meshCuts M))
    (W : ∀ e : Edge G, T.OrderedCutTraversal M X.val e) :
    Fintype (T.AllActualGapIndices M X W) := by
  classical
  infer_instance

instance instFintypeTriangleGapIndex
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
    (W : ∀ e : Edge G, T.OrderedCutTraversal M X.val e)
    (p : Triple (V := V)) (r s : Fin 3) :
    Fintype (T.TriangleGapIndex M hB hM hsub hcompat hmax X hr hv hg hF W p r s) := by
  classical
  letI : Finite (T.TriangleGapIndex M hB hM hsub hcompat hmax X hr hv hg hF W p r s) :=
    Finite.of_injective (fun g => g.1) Subtype.val_injective
  exact Fintype.ofFinite _


end GenericTriangleSystem
end PSS.Topology
