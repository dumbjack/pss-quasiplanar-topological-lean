module

public import PSS.Topology.MeshEulerInstantiation
public import PSS.Topology.MeshLinearResources

@[expose] public section

/-!
# Generic Mesh Budget Glue

Bridges corner-cardinality bounds for `GenericTriangleSystem` with the linear
`MeshResourceBudget` interface, planar Euler bounds, oriented-side bounds, and
explicit charging inequalities.
-/

namespace PSS.Topology

open GenericTriangleSystem

/-- 1. Any edge/face counts bounded by `6 * |Corner|` and `2 * |Corner|` satisfy
`MeshResourceBudget` whenever `2 * |Corner| ≤ 3 * |V| + 1`. -/
theorem corner_card_le_linear_budget
    {V : Type*} [LinearOrder V] [Fintype V]
    (M T : ℕ)
    (hc : 2 * Fintype.card (Corner (V := V)) ≤ 3 * Fintype.card V + 1)
    (hM : M ≤ 6 * Fintype.card (Corner (V := V)))
    (hT : T ≤ 2 * Fintype.card (Corner (V := V))) :
    MeshResourceBudget M T (Fintype.card V) where
  edges_le := by omega
  faces_le := by omega

/-- 2. A `GenericTriangleSystem` satisfies `MeshResourceBudget` for its selected
segments and canonical faces whenever `2 * |Corner| ≤ 3 * |V| + 1`. -/
theorem generic_triangle_system_budget_of_corner_bound
    {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
    (T : GenericTriangleSystem D C F)
    (M : Set (Set Point))
    (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner)
    (hc : 2 * Fintype.card (Corner (V := V)) ≤ 3 * Fintype.card V + 1) :
    MeshResourceBudget hM.toFinset.card (T.canonicalFaces M).card (Fintype.card V) :=
  corner_card_le_linear_budget
    hM.toFinset.card
    (T.canonicalFaces M).card
    hc
    (T.selectedSegments_card_le M hB hM hsub hcompat hmax)
    (T.canonicalFaces_card_le M)

/-- 3. Certificate asserting that `c := Fintype.card (Corner (V := V))` obeys
the linear bound `2 * c ≤ 3 * Fintype.card V + 1`. -/
structure CornerBudgetCertificate (V : Type*) [LinearOrder V] [Fintype V] where
  hc : 2 * Fintype.card (Corner (V := V)) ≤ 3 * Fintype.card V + 1

namespace CornerBudgetCertificate

/-- Corner cardinality recorded by the certificate. -/
abbrev c {V : Type*} [LinearOrder V] [Fintype V]
    (_cert : CornerBudgetCertificate V) : ℕ :=
  Fintype.card (Corner (V := V))

/-- Yields `MeshResourceBudget` for `selectedSegments` and `canonicalFaces`. -/
theorem budget_of_generic
    {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
    (cert : CornerBudgetCertificate V)
    (T : GenericTriangleSystem D C F)
    (M : Set (Set Point))
    (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner) :
    MeshResourceBudget hM.toFinset.card (T.canonicalFaces M).card (Fintype.card V) :=
  generic_triangle_system_budget_of_corner_bound T M hB hM hsub hcompat hmax cert.hc

/-- Linear upper bound on the number of oriented sides of selected segments. -/
theorem oriented_sides_le
    {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
    (cert : CornerBudgetCertificate V)
    (T : GenericTriangleSystem D C F)
    (M : Set (Set Point))
    (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner) :
    2 * hM.toFinset.card ≤ 2 * (9 * Fintype.card V + 3) :=
  Nat.mul_le_mul_left 2 (cert.budget_of_generic T M hB hM hsub hcompat hmax).edges_le

/-- Explicit `60 * k^2 * n` charging bound from a `CornerBudgetCertificate`. -/
theorem charging_le_60_k2_n
    {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
    (cert : CornerBudgetCertificate V)
    (T : GenericTriangleSystem D C F)
    (M : Set (Set Point))
    (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner)
    {k : ℕ}
    (hk : 2 ≤ k)
    (hn : 1 ≤ Fintype.card V) :
    (k - 1) * (2 * hM.toFinset.card) + 6 * k ^ 2 * (T.canonicalFaces M).card ≤
      60 * k ^ 2 * Fintype.card V :=
  (oriented_side_charging_of_budget
    (cert.budget_of_generic T M hB hM hsub hcompat hmax) hn (by omega)).1

/-- Weakened `180 * k^2 * n` charging bound from a `CornerBudgetCertificate`. -/
theorem charging_le_180_k2_n
    {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
    (cert : CornerBudgetCertificate V)
    (T : GenericTriangleSystem D C F)
    (M : Set (Set Point))
    (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner)
    {k : ℕ}
    (hk : 2 ≤ k)
    (hn : 1 ≤ Fintype.card V) :
    (k - 1) * (2 * hM.toFinset.card) + 6 * k ^ 2 * (T.canonicalFaces M).card ≤
      180 * k ^ 2 * Fintype.card V := by
  have h60 := cert.charging_le_60_k2_n T M hB hM hsub hcompat hmax hk hn
  have hstep : 60 * k ^ 2 * Fintype.card V ≤ 180 * k ^ 2 * Fintype.card V := by
    apply Nat.mul_le_mul_right
    exact Nat.mul_le_mul_right (k ^ 2) (by decide : 60 ≤ 180)
  exact Nat.le_trans h60 hstep

end CornerBudgetCertificate

/-- 4. Adding a single face preserves `MeshResourceBudget` when `T ≤ 5 * n`. -/
theorem MeshResourceBudget.add_faces_slack
    {M T n : ℕ}
    (hM : M ≤ 9 * n + 3)
    (hT : T ≤ 5 * n) :
    MeshResourceBudget M (T + 1) n where
  edges_le := hM
  faces_le := by omega

/-- 5. Planar Euler face and edge bounds imply `MeshResourceBudget`. -/
theorem euler_budget_of_planar_bound
    {e f v : ℕ}
    (hv : 3 ≤ v)
    (hf : f ≤ 2 * v - 4)
    (he : e ≤ 3 * v - 6) :
    MeshResourceBudget e f v where
  edges_le := by omega
  faces_le := by omega

/-- 6. Explicit planar charging bounds `≤ 18 * k^2 * n ≤ 180 * k^2 * n`. -/
theorem planar_charging_bound_explicit
    {n k e f : ℕ}
    (hn : 3 ≤ n)
    (hk : 2 ≤ k)
    (he : e ≤ 3 * n - 6)
    (hf : f ≤ 2 * n - 4) :
    (k - 1) * (2 * e) + 6 * k ^ 2 * f ≤ 18 * k ^ 2 * n ∧
      18 * k ^ 2 * n ≤ 180 * k ^ 2 * n := by
  have hk_sq : k ≤ k ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_self k
  have hk1_le : k - 1 ≤ k ^ 2 := Nat.le_trans (Nat.sub_le k 1) hk_sq
  have h1 : (k - 1) * (2 * e) ≤ 6 * (k ^ 2 * n) := by
    calc
      (k - 1) * (2 * e)
          ≤ k ^ 2 * (6 * n) := Nat.mul_le_mul hk1_le (by omega)
      _ = 6 * (k ^ 2 * n) := by ring
  have h2 : 6 * k ^ 2 * f ≤ 12 * (k ^ 2 * n) := by
    calc
      6 * k ^ 2 * f
          ≤ 6 * k ^ 2 * (2 * n) := Nat.mul_le_mul_left (6 * k ^ 2) (by omega)
      _ = 12 * (k ^ 2 * n) := by ring
  refine ⟨?_, ?_⟩
  · calc
      (k - 1) * (2 * e) + 6 * k ^ 2 * f
          ≤ 6 * (k ^ 2 * n) + 12 * (k ^ 2 * n) := Nat.add_le_add h1 h2
      _ = 18 * k ^ 2 * n := by ring
  · apply Nat.mul_le_mul_right
    exact Nat.mul_le_mul_right (k ^ 2) (by decide : 18 ≤ 180)

/-- 7. Corner-vs-Euler linear ratio identities and bounds. -/
theorem corner_vs_euler_ratio
    (c v : ℕ)
    (hc : c ≤ 2 * v) :
    6 * c + 2 * c = 8 * c ∧ 6 * c ≤ 12 * v ∧ 2 * c ≤ 4 * v := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

end PSS.Topology
