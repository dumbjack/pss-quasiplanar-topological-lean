module

public import PSS.Topology.ConcreteTrajectoryStep
public import PSS.Topology.OrientedSideSystemBridge

@[expose] public section

/-!
# Generic Trajectory Glue

Glue layer connecting per-side threshold trajectory bundles
(`PSS.Topology.ThresholdTrajectoryBundle`) with generic oriented mesh-side
families (`GenericTriangleSystem.OrientedTrajectorySystemFamily` and
`GenericTriangleSystem.OrientedSideSystemFamily`), together with coordinate
reversal, involutive side reversal, and opposite-branch split detection.
-/

namespace PSS.Topology

section ReversedOrder

/-- Reversed real-valued coordinate ordering on a type `α`. -/
def ReversedCoordinateOrder {α : Type*} (pos : α → ℝ) : α → ℝ :=
  fun x => -pos x

theorem reversedCoordinate_injective {α : Type*} {pos : α → ℝ}
    (hpos : Function.Injective pos) :
    Function.Injective (ReversedCoordinateOrder pos) := by
  intro a b hab
  exact hpos (neg_injective hab)

theorem reversedCoordinate_lt_iff {α : Type*} (pos : α → ℝ) (a b : α) :
    ReversedCoordinateOrder pos a < ReversedCoordinateOrder pos b ↔ pos b < pos a := by
  simp [ReversedCoordinateOrder, neg_lt_neg_iff]

theorem reversedCoordinate_equiv_rank {α : Type*} (pos : α → ℝ) (a b : α) :
    (ReversedCoordinateOrder pos a < ReversedCoordinateOrder pos b ↔ pos b < pos a) ∧
      (ReversedCoordinateOrder pos a ≠ ReversedCoordinateOrder pos b ↔ pos a ≠ pos b) := by
  refine ⟨reversedCoordinate_lt_iff pos a b, ?_⟩
  simp [ReversedCoordinateOrder, neg_inj]

end ReversedOrder

section SideReversal

/-- Data packaging an involutive side reversal that negates coordinate positions
and preserves edge projections. -/
structure SideReversalData (α : Type*) {E : Type*} where
  equiv : α ≃ α
  involutive : equiv.trans equiv = Equiv.refl α
  pos : α → ℝ
  edge : α → E
  pos_equiv : ∀ x, pos (equiv x) = -pos x
  edge_equiv : ∀ x, edge (equiv x) = edge x

theorem SideReversalData.equiv_injective {α E : Type*} (R : SideReversalData α (E := E)) :
    Function.Injective R.equiv :=
  R.equiv.injective

theorem SideReversalData.equiv_involutive {α E : Type*}
    (R : SideReversalData α (E := E)) (x : α) :
    R.equiv (R.equiv x) = x :=
  congrArg (fun e : α ≃ α => e x) R.involutive

theorem SideReversalData.rank_reverse {α E : Type*} (R : SideReversalData α (E := E))
    {β : Type*} [Preorder β] (rank : α → β)
    (hrank : ∀ a b, rank a < rank b ↔ R.pos a < R.pos b)
    (a b : α) :
    rank (R.equiv a) < rank (R.equiv b) ↔ rank b < rank a := by
  rw [hrank (R.equiv a) (R.equiv b), R.pos_equiv a, R.pos_equiv b, neg_lt_neg_iff, ← hrank b a]

end SideReversal

section ThresholdCrossing

/-- Opposite-branch split predicate for two strictly ordered events exiting along
distinct boolean threshold branches. -/
def IsOppositeBranchSplit {α : Type*} (pos : α → ℝ) (branch : α → Bool) (a b : α) : Prop :=
  a ≠ b ∧ pos a < pos b ∧ branch a ≠ branch b

theorem threshold_pair_crossing_of_strict_order {α : Type*}
    (pos : α → ℝ) (branch : α → Bool) {a b : α}
    (hne : a ≠ b)
    (horder : pos a < pos b)
    (ha : branch a = true)
    (hb : branch b = false) :
    IsOppositeBranchSplit pos branch a b := by
  refine ⟨hne, horder, ?_⟩
  simp [ha, hb]

theorem threshold_pair_crossing_of_strict_order_ne {α : Type*}
    (pos : α → ℝ) (branch : α → Bool) {a b : α}
    (horder : pos a < pos b)
    (ha : branch a = true)
    (hb : branch b = false) :
    IsOppositeBranchSplit pos branch a b := by
  refine threshold_pair_crossing_of_strict_order pos branch ?_ horder ha hb
  intro h
  subst h
  exact (lt_irrefl (pos a)) horder

end ThresholdCrossing

section OrientedFamily

/-- Generic family assigning a `ThresholdTrajectoryBundle` to each oriented side
`q : R` with edge-projection agreement against `baseEdge`. -/
structure OrientedSideThresholdFamily
    {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    {R : Type*} (D : Drawing G) (Side : Type*)
    (Ev : R → Type*) [∀ q, Fintype (Ev q)]
    (baseEdge : ∀ q, Ev q → Edge G) where
  bundle : ∀ q : R, ThresholdTrajectoryBundle D Side (Ev q)
  edge_eq : ∀ (q : R) (x : Ev q), (bundle q).edge x = baseEdge q x

/-- Build a family of `TwoSidedTrajectorySystem` values from an
`OrientedSideThresholdFamily`. -/
noncomputable def OrientedSideThresholdFamily.toTwoSidedFamily
    {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    {R : Type*} {D : Drawing G} {Side : Type*}
    {Ev : R → Type*} [∀ q, Fintype (Ev q)]
    {baseEdge : ∀ q, Ev q → Edge G}
    (F : OrientedSideThresholdFamily D Side Ev baseEdge)
    (hkey_head : ∀ t₁ t₂ : TrajPath Side, t₁.key = t₂.key → t₁.headPos = t₂.headPos) :
    ∀ q : R, TwoSidedTrajectorySystem D Side (Ev q) :=
  fun q => (F.bundle q).toTwoSidedTrajectorySystem hkey_head

theorem OrientedSideThresholdFamily.toTwoSidedFamily_edge_eq
    {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    {R : Type*} {D : Drawing G} {Side : Type*}
    {Ev : R → Type*} [∀ q, Fintype (Ev q)]
    {baseEdge : ∀ q, Ev q → Edge G}
    (F : OrientedSideThresholdFamily D Side Ev baseEdge)
    (hkey_head : ∀ t₁ t₂ : TrajPath Side, t₁.key = t₂.key → t₁.headPos = t₂.headPos)
    (q : R) (x : Ev q) :
    (F.toTwoSidedFamily hkey_head q).edge x = baseEdge q x := by
  simpa [OrientedSideThresholdFamily.toTwoSidedFamily,
    ThresholdTrajectoryBundle.toTwoSidedTrajectorySystem,
    ThresholdTrajectoryBundle.toMeshSideTrajectoryWitness,
    mkTwoSidedTrajectorySystem] using F.edge_eq q x

/-- Package a `GenericTriangleSystem.OrientedTrajectorySystemFamily` directly into
`GenericTriangleSystem.OrientedSideSystemFamily` via
`OrientedTrajectorySystemFamily.toOrientedSideSystemFamily`. -/
noncomputable def toGenericOrientedSideSystemFamily
    {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V} {D : Drawing G}
    {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
    {T : GenericTriangleSystem D C F} {M : Set (Set Point)}
    {hsub : M ⊆ T.candidateSegments}
    {X : FiniteCutDrawing G (GenericTriangleSystem.meshCuts M)} {Side : Type*}
    [∀ q : GenericTriangleSystem.OrientedMeshSide M,
      Fintype (T.MeshSideEvent M hsub X q.1 q.2)]
    (Ftraj : T.OrientedTrajectorySystemFamily M hsub X Side) :
    T.OrientedSideSystemFamily M hsub X :=
  Ftraj.toOrientedSideSystemFamily

end OrientedFamily

end PSS.Topology
