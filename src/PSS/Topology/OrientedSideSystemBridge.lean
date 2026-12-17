module

public import PSS.Topology.OrientedSideSystemFamily
public import PSS.Topology.TrajectoryPairOrder

@[expose] public section

noncomputable section
namespace PSS.Topology.GenericTriangleSystem

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
variable (T : GenericTriangleSystem D C F)

/-- A family of two-sided trajectory systems indexed by oriented mesh sides,
whose induced crossing-system `edge` maps agree with the underlying `MeshSideEvent`. -/
structure OrientedTrajectorySystemFamily
    (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (X : FiniteCutDrawing G (meshCuts M)) (Side : Type*)
    [∀ q : OrientedMeshSide M, Fintype (T.MeshSideEvent M hsub X q.1 q.2)] where
  trajSystem : ∀ q : OrientedMeshSide M,
    PSS.Topology.TwoSidedTrajectorySystem D Side (T.MeshSideEvent M hsub X q.1 q.2)
  edge_eq : ∀ (q : OrientedMeshSide M) (x : T.MeshSideEvent M hsub X q.1 q.2),
    (trajSystem q).toTwoOrderCrossingSystem.edge x = x.1

/-- Bridge from an `OrientedTrajectorySystemFamily` to an `OrientedSideSystemFamily`
via `TwoSidedTrajectorySystem.toTwoOrderCrossingSystem`. -/
def OrientedTrajectorySystemFamily.toOrientedSideSystemFamily
    {M : Set (Set Point)} {hsub : M ⊆ T.candidateSegments}
    {X : FiniteCutDrawing G (meshCuts M)} {Side : Type*}
    [∀ q : OrientedMeshSide M, Fintype (T.MeshSideEvent M hsub X q.1 q.2)]
    (Ftraj : T.OrientedTrajectorySystemFamily M hsub X Side) :
    T.OrientedSideSystemFamily M hsub X where
  system q := (Ftraj.trajSystem q).toTwoOrderCrossingSystem
  edge_eq := Ftraj.edge_eq

/-- Edge-projection agreement for the crossing-system family induced by
an `OrientedTrajectorySystemFamily`. -/
theorem orientedSideSystemFamily_edge_eq
    {M : Set (Set Point)} {hsub : M ⊆ T.candidateSegments}
    {X : FiniteCutDrawing G (meshCuts M)} {Side : Type*}
    [∀ q : OrientedMeshSide M, Fintype (T.MeshSideEvent M hsub X q.1 q.2)]
    (Ftraj : T.OrientedTrajectorySystemFamily M hsub X Side)
    (q : OrientedMeshSide M) (x : T.MeshSideEvent M hsub X q.1 q.2) :
    ((Ftraj.toOrientedSideSystemFamily).system q).edge x = x.1 :=
  Ftraj.edge_eq q x

/-- Edge agreement specialized to the actual passage entry resource. -/
theorem actualPassageEntryResource_edge_eq
    {M : Set (Set Point)} {hsub : M ⊆ T.candidateSegments}
    {X : FiniteCutDrawing G (meshCuts M)} {Side : Type*}
    [∀ q : OrientedMeshSide M, Fintype (T.MeshSideEvent M hsub X q.1 q.2)]
    (Ftraj : T.OrientedTrajectorySystemFamily M hsub X Side)
    (p : Triple (V := V)) (hp : T.EmptyFace M p.1 p.2.1 p.2.2)
    (r : Fin 3) (d : Fin 2)
    (x : T.MeshSideEvent M hsub X
      (T.actualPassageEntryResource M p hp r d).1
      (T.actualPassageEntryResource M p hp r d).2) :
    ((Ftraj.toOrientedSideSystemFamily).system
      (T.actualPassageEntryResource M p hp r d)).edge x = x.1 :=
  Ftraj.edge_eq (T.actualPassageEntryResource M p hp r d) x

/-- Edge agreement specialized to the actual passage exit resource. -/
theorem actualPassageExitResource_edge_eq
    {M : Set (Set Point)} {hsub : M ⊆ T.candidateSegments}
    {X : FiniteCutDrawing G (meshCuts M)} {Side : Type*}
    [∀ q : OrientedMeshSide M, Fintype (T.MeshSideEvent M hsub X q.1 q.2)]
    (Ftraj : T.OrientedTrajectorySystemFamily M hsub X Side)
    (p : Triple (V := V)) (hp : T.EmptyFace M p.1 p.2.1 p.2.2)
    (s : Fin 3) (d : Fin 2)
    (x : T.MeshSideEvent M hsub X
      (T.actualPassageExitResource M p hp s d).1
      (T.actualPassageExitResource M p hp s d).2) :
    ((Ftraj.toOrientedSideSystemFamily).system
      (T.actualPassageExitResource M p hp s d)).edge x = x.1 :=
  Ftraj.edge_eq (T.actualPassageExitResource M p hp s d) x

/-- Generic wrapper forwarding an `OrientedTrajectorySystemFamily` through any
`OrientedSideSystemFamily`-based constructor (e.g. `actualPassageSidePairDataFromSystems`). -/
def actualPassageSidePairDataFromTrajectories
    {M : Set (Set Point)} {hsub : M ⊆ T.candidateSegments}
    {X : FiniteCutDrawing G (meshCuts M)} {Side : Type*} {β : Type*}
    [∀ q : OrientedMeshSide M, Fintype (T.MeshSideEvent M hsub X q.1 q.2)]
    (Ftraj : T.OrientedTrajectorySystemFamily M hsub X Side)
    (fromSystems : T.OrientedSideSystemFamily M hsub X → β) : β :=
  fromSystems Ftraj.toOrientedSideSystemFamily

/-- Strict-order equivalence for a rank map transported along a continuation `f`
that intertwines with a strictly monotone re-indexing `g`. -/
theorem rank_lt_iff_of_comp_strictMono
    {α β γ₁ γ₂ : Type*} [LinearOrder γ₁] [Preorder γ₂]
    (rank₁ : α → γ₁) (rank₂ : β → γ₂) (f : α → β) (g : γ₁ → γ₂)
    (hg : StrictMono g)
    (hcomp : ∀ a, rank₂ (f a) = g (rank₁ a))
    (a₁ a₂ : α) :
    rank₁ a₁ < rank₁ a₂ ↔ rank₂ (f a₁) < rank₂ (f a₂) := by
  rw [hcomp a₁, hcomp a₂]
  exact hg.lt_iff_lt.symm

/-- Derives both `hLeft` and `hRight` order-compatibility obligations for a pair of
systems when left/right ranks commute with a continuation map `f` and strictly
monotone maps `gL`, `gR`. -/
theorem pairRank_protocols_of_continuation
    {α β γL₁ γL₂ γR₁ γR₂ : Type*}
    [LinearOrder γL₁] [Preorder γL₂]
    [LinearOrder γR₁] [Preorder γR₂]
    (leftRank₁ : α → γL₁) (leftRank₂ : β → γL₂)
    (rightRank₁ : α → γR₁) (rightRank₂ : β → γR₂)
    (f : α → β) (gL : γL₁ → γL₂) (gR : γR₁ → γR₂)
    (hgL : StrictMono gL) (hgR : StrictMono gR)
    (hcompL : ∀ a, leftRank₂ (f a) = gL (leftRank₁ a))
    (hcompR : ∀ a, rightRank₂ (f a) = gR (rightRank₁ a)) :
    (∀ a₁ a₂, leftRank₁ a₁ < leftRank₁ a₂ ↔ leftRank₂ (f a₁) < leftRank₂ (f a₂)) ∧
    (∀ a₁ a₂, rightRank₁ a₁ < rightRank₁ a₂ ↔ rightRank₂ (f a₁) < rightRank₂ (f a₂)) :=
  ⟨rank_lt_iff_of_comp_strictMono leftRank₁ leftRank₂ f gL hgL hcompL,
   rank_lt_iff_of_comp_strictMono rightRank₁ rightRank₂ f gR hgR hcompR⟩

/-- Direct specialization when continuation `f` preserves both `leftRank` and
`rightRank` identically. -/
theorem pairRank_protocols_of_rank_eq
    {α β γL γR : Type*} [LT γL] [LT γR]
    (leftRank₁ : α → γL) (leftRank₂ : β → γL)
    (rightRank₁ : α → γR) (rightRank₂ : β → γR)
    (f : α → β)
    (hEqL : ∀ a, leftRank₂ (f a) = leftRank₁ a)
    (hEqR : ∀ a, rightRank₂ (f a) = rightRank₁ a) :
    (∀ a₁ a₂, leftRank₁ a₁ < leftRank₁ a₂ ↔ leftRank₂ (f a₁) < leftRank₂ (f a₂)) ∧
    (∀ a₁ a₂, rightRank₁ a₁ < rightRank₁ a₂ ↔ rightRank₂ (f a₁) < rightRank₂ (f a₂)) := by
  constructor
  · intro a₁ a₂
    rw [hEqL a₁, hEqL a₂]
  · intro a₁ a₂
    rw [hEqR a₁, hEqR a₂]

end PSS.Topology.GenericTriangleSystem
