module

public import PSS.Topology.ActualPassageOrientedEvents

@[expose] public section

set_option maxHeartbeats 600000

noncomputable section
namespace PSS.Topology
namespace GenericTriangleSystem

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
variable (T : GenericTriangleSystem D C F)

/-- A resource is a physical selected mesh side together with one of
its two orientations. -/
abbrev OrientedMeshSide (M : Set (Set Point)) := ↥M × Fin 2

/-- The global two-order crossing systems required by the paper's
oriented-side charging argument. Each system is defined on all actual
intersection events of one oriented mesh side. -/
structure OrientedSideSystemFamily
    (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (X : FiniteCutDrawing G (meshCuts M)) where
  system : ∀ q : OrientedMeshSide M,
    TwoOrderCrossingSystem D (T.MeshSideEvent M hsub X q.1 q.2)
  edge_eq : ∀ (q : OrientedMeshSide M) (x : T.MeshSideEvent M hsub X q.1 q.2),
    (system q).edge x = x.1

/-- The resource corresponding to the entry side of an actual passage. -/
def actualPassageEntryResource
    (M : Set (Set Point))
    (p : Triple (V := V)) (hp : T.EmptyFace M p.1 p.2.1 p.2.2)
    (r : Fin 3) (d : Fin 2) : OrientedMeshSide M :=
  (⟨T.faceSide p r, T.faceSide_mem hp r⟩, d)

/-- The resource corresponding to the exit side of an actual passage. -/
def actualPassageExitResource
    (M : Set (Set Point))
    (p : Triple (V := V)) (hp : T.EmptyFace M p.1 p.2.1 p.2.2)
    (s : Fin 3) (d : Fin 2) : OrientedMeshSide M :=
  (⟨T.faceSide p s, T.faceSide_mem hp s⟩, d)

/-- The oriented-side resource set has exactly twice as many elements
as the underlying finite set of physical mesh sides. -/
theorem orientedMeshSide_card
    (M : Set (Set Point)) [Fintype (↥M)] :
    Fintype.card (OrientedMeshSide M) = 2 * Fintype.card (↥M) := by
  classical
  simp [OrientedMeshSide, Fintype.card_prod]
  ring

/-- Instantiate actual `SidePairData` directly from a global family of
oriented-side crossing systems. The only remaining geometric premises
are the restrictions of the two global orders to the actual passage set. -/
noncomputable def actualPassageSidePairDataFromSystems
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
    (O : T.OrientedSideSystemFamily M hsub X)
    (hLeft : ∀ g h,
      (O.system (T.actualPassageEntryResource M p hp r d₁)).leftRank
          (T.actualPassageEntryEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₁ g) <
        (O.system (T.actualPassageEntryResource M p hp r d₁)).leftRank
          (T.actualPassageEntryEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₁ h) ↔
      (O.system (T.actualPassageExitResource M p hp s d₂)).leftRank
          (T.actualPassageExitEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₂ g) <
        (O.system (T.actualPassageExitResource M p hp s d₂)).leftRank
          (T.actualPassageExitEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₂ h))
    (hRight : ∀ g h,
      (O.system (T.actualPassageEntryResource M p hp r d₁)).rightRank
          (T.actualPassageEntryEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₁ g) <
        (O.system (T.actualPassageEntryResource M p hp r d₁)).rightRank
          (T.actualPassageEntryEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₁ h) ↔
      (O.system (T.actualPassageExitResource M p hp s d₂)).rightRank
          (T.actualPassageExitEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₂ g) <
        (O.system (T.actualPassageExitResource M p hp s d₂)).rightRank
          (T.actualPassageExitEventDir M hB hM hsub hcompat hmax X hr hv hg hF W p hp r s hrs d₂ h)) :
    SidePairData
      (O.system (T.actualPassageEntryResource M p hp r d₁))
      (O.system (T.actualPassageExitResource M p hp s d₂)) := by
  exact T.actualPassageSidePairDataDir M hB hM hsub hcompat hmax X hr hv hg hn hF W
    p hp r s hrs d₁ d₂
    (O.system (T.actualPassageEntryResource M p hp r d₁))
    (O.system (T.actualPassageExitResource M p hp s d₂))
    (O.edge_eq (T.actualPassageEntryResource M p hp r d₁))
    (O.edge_eq (T.actualPassageExitResource M p hp s d₂))
    hLeft hRight

end GenericTriangleSystem
end PSS.Topology
