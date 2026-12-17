module

public import PSS.Topology.OrientedSideSystemFamily
public import Mathlib.Logic.Relation

@[expose] public section

namespace PSS.Topology

/-- Flip the side orientation on an edge–side pair `(e, s) : α × Fin 2`. -/
def flipOrientedSide {α : Type*} (q : α × Fin 2) : α × Fin 2 :=
  (q.1, 1 - q.2)

/-- `flipOrientedSide` is an involution. -/
theorem flipOrientedSide_involutive {α : Type*} :
    Function.Involutive (flipOrientedSide (α := α)) := by
  intro ⟨a, s⟩
  simp only [flipOrientedSide]
  congr 1
  fin_cases s <;> rfl

/-- `flipOrientedSide` never fixes a point. -/
theorem flipOrientedSide_ne_self {α : Type*} (q : α × Fin 2) :
    flipOrientedSide q ≠ q := by
  rcases q with ⟨a, s⟩
  intro h
  have hs : 1 - s = s := congrArg Prod.snd h
  fin_cases s <;> exact absurd hs (by decide)

/-- Fixed-point-freeness form of `flipOrientedSide_ne_self`. -/
theorem flipOrientedSide_fixed_point_free {α : Type*} :
    ∀ q : α × Fin 2, flipOrientedSide q ≠ q :=
  flipOrientedSide_ne_self

/-- Cardinality of the oriented-side product type `α × Fin 2`. -/
theorem flipOrientedSide_card_eq {α : Type*} [Fintype α] :
    Fintype.card (α × Fin 2) = 2 * Fintype.card α := by
  rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]

/-- Cardinality of oriented edges `E × Fin 2`. -/
theorem card_orientedEdge_eq {E : Type*} [Fintype E] :
    Fintype.card (E × Fin 2) = 2 * Fintype.card E :=
  flipOrientedSide_card_eq

/-- Oriented-edge form of face–edge double counting:
if each face `f : F` maps its 3 boundary sides injectively into `E × Fin 2`,
then `3 * |F| ≤ |E × Fin 2|`. -/
theorem three_mul_face_card_le_card_orientedEdge
    {F E : Type*} [Fintype F] [Fintype E]
    (bd : F → Fin 3 → E × Fin 2)
    (hbd : Function.Injective (fun p : F × Fin 3 => bd p.1 p.2)) :
    3 * Fintype.card F ≤ Fintype.card (E × Fin 2) := by
  calc
    3 * Fintype.card F = Fintype.card (F × Fin 3) := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
    _ ≤ Fintype.card (E × Fin 2) :=
      Fintype.card_le_of_injective _ hbd

/-- Standard face–edge double-counting bound `3 * |F| ≤ 2 * |E|`. -/
theorem three_mul_face_card_le_two_mul_edge_card
    {F E : Type*} [Fintype F] [Fintype E]
    (bd : F → Fin 3 → E × Fin 2)
    (hbd : Function.Injective (fun p : F × Fin 3 => bd p.1 p.2)) :
    3 * Fintype.card F ≤ 2 * Fintype.card E := by
  calc
    3 * Fintype.card F ≤ Fintype.card (E × Fin 2) :=
      three_mul_face_card_le_card_orientedEdge bd hbd
    _ = 2 * Fintype.card E :=
      card_orientedEdge_eq

/-- A subset closed under `adj` is also closed under `Relation.ReflTransGen adj`. -/
theorem mem_of_reflTransGen_closed
    {α : Type*} {adj : α → α → Prop} {S : Finset α}
    (hclosed : ∀ x ∈ S, ∀ y, adj x y → y ∈ S)
    {x y : α} (hx : x ∈ S) (hxy : Relation.ReflTransGen adj x y) :
    y ∈ S := by
  induction hxy with
  | refl => exact hx
  | tail _ hstep ih => exact hclosed _ ih _ hstep

/-- In a connected finite graph, any nonempty `adj`-closed `Finset` equals `Finset.univ`. -/
theorem eq_univ_of_nonempty_closed_connected
    {α : Type*} [Fintype α] {adj : α → α → Prop} {S : Finset α}
    (hne : S.Nonempty)
    (hclosed : ∀ x ∈ S, ∀ y, adj x y → y ∈ S)
    (hconn : ∀ x y : α, Relation.ReflTransGen adj x y) :
    S = Finset.univ := by
  rcases hne with ⟨x₀, hx₀⟩
  apply Finset.eq_univ_of_forall
  intro y
  exact mem_of_reflTransGen_closed hclosed hx₀ (hconn x₀ y)

/-- Cardinality corollary of `eq_univ_of_nonempty_closed_connected`. -/
theorem card_eq_of_nonempty_closed_connected
    {α : Type*} [Fintype α] {adj : α → α → Prop} {S : Finset α}
    (hne : S.Nonempty)
    (hclosed : ∀ x ∈ S, ∀ y, adj x y → y ∈ S)
    (hconn : ∀ x y : α, Relation.ReflTransGen adj x y) :
    S.card = Fintype.card α := by
  rw [eq_univ_of_nonempty_closed_connected hne hclosed hconn, Finset.card_univ]

/-- `flipOrientedSide` is an involution on `GenericTriangleSystem.OrientedMeshSide M`. -/
theorem orientedSide_flip_involutive {M : Set (Set Point)} :
    Function.Involutive
      (fun q : GenericTriangleSystem.OrientedMeshSide M => flipOrientedSide q) :=
  flipOrientedSide_involutive

/-- `flipOrientedSide` has no fixed points on `GenericTriangleSystem.OrientedMeshSide M`. -/
theorem orientedSide_flip_ne_self {M : Set (Set Point)}
    (q : GenericTriangleSystem.OrientedMeshSide M) :
    flipOrientedSide q ≠ q :=
  flipOrientedSide_ne_self q

/-- Specialization of face–edge double counting to `GenericTriangleSystem.OrientedMeshSide M`. -/
theorem three_mul_face_card_le_orientedSide_card
    {F : Type*} [Fintype F]
    {M : Set (Set Point)}
    (bd : F → Fin 3 → GenericTriangleSystem.OrientedMeshSide M)
    [Fintype (↥M)]
    (hbd : Function.Injective (fun p : F × Fin 3 => bd p.1 p.2)) :
    3 * Fintype.card F ≤ 2 * Fintype.card (↥M) := by
  calc
    3 * Fintype.card F ≤ Fintype.card (GenericTriangleSystem.OrientedMeshSide M) :=
      three_mul_face_card_le_card_orientedEdge bd hbd
    _ = 2 * Fintype.card (↥M) :=
      GenericTriangleSystem.orientedMeshSide_card M

end PSS.Topology
