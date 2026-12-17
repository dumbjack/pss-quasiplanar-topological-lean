module

public import PSS.Topology.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section

namespace PSS
namespace Topology

/-- Finite charging principle: if every object is assigned one resource and
each resource receives at most B objects, then |objects| ≤ B · |resources|. -/
theorem card_le_mul_of_fiber_bound
    {C R : Type*} [Fintype C] [Fintype R]
    [DecidableEq C] [DecidableEq R]
    (assign : C → R) (B : ℕ)
    (hload : ∀ r : R, Fintype.card {c : C // assign c = r} ≤ B) :
    Fintype.card C ≤ B * Fintype.card R := by
  classical
  let e : C ≃ Σ r : R, {c : C // assign c = r} :=
    { toFun := fun c => ⟨assign c, ⟨c, rfl⟩⟩
      invFun := fun x => x.2.1
      left_inv := by
        intro c
        rfl
      right_inv := by
        rintro ⟨r, ⟨c, hc⟩⟩
        cases hc
        rfl }
  calc
    Fintype.card C = Fintype.card (Σ r : R, {c : C // assign c = r}) :=
      Fintype.card_congr e
    _ = ∑ r : R, Fintype.card {c : C // assign c = r} :=
      Fintype.card_sigma
    _ ≤ ∑ r : R, B := by
      exact Finset.sum_le_sum fun r hr => hload r
    _ = Fintype.card R * B := by simp
    _ = B * Fintype.card R := Nat.mul_comm _ _

/-- The resource count in the triangulation scheme of the 2026 proof:
two orientations for each of 9n+3 triangulation edges, plus 5n+1 triangles. -/
def PaperResourceCount (n : ℕ) : ℕ := 2 * (9 * n + 3) + (5 * n + 1)

theorem paperResourceCount_eq (n : ℕ) :
    PaperResourceCount n = 23 * n + 7 := by
  simp [PaperResourceCount]
  omega

/-- The elementary numerical estimate used after bounding every resource
load by 6 k². -/
theorem paper_resource_count_bound (n k : ℕ) (hn : 1 ≤ n) :
    6 * k^2 * (23 * n + 7) ≤ 180 * k^2 * n := by
  have h7 : 7 ≤ 7 * n := Nat.mul_le_mul_left 7 hn
  have hsum : 23 * n + 7 ≤ 30 * n := by
    calc
      23 * n + 7 ≤ 23 * n + 7 * n := Nat.add_le_add_left h7 (23 * n)
      _ = (23 + 7) * n := by rw [← Nat.add_mul]
      _ = 30 * n := by norm_num
  calc
    6 * k^2 * (23 * n + 7) ≤ 6 * k^2 * (30 * n) :=
      Nat.mul_le_mul_left (6 * k^2) hsum
    _ = 180 * k^2 * n := by
      calc
        6 * k^2 * (30 * n) = (6 * 30) * (k^2 * n) := by ac_rfl
        _ = 180 * (k^2 * n) := by norm_num
        _ = 180 * k^2 * n := by ac_rfl

/-- Conditional topological charging bound: once a proof supplies one
resource per curve and proves a 6 k² load bound for each resource, the
paper's triangulation resource count gives the explicit 180 k² n estimate. -/
theorem paper_style_bound_from_charging
    {C : Type*} [Fintype C] [DecidableEq C]
    (n k : ℕ) (hn : 1 ≤ n)
    (assign : C → Fin (PaperResourceCount n))
    (hload : ∀ r : Fin (PaperResourceCount n),
      Fintype.card {c : C // assign c = r} ≤ 6 * k^2) :
    Fintype.card C ≤ 180 * k^2 * n := by
  have hcard := card_le_mul_of_fiber_bound assign (6 * k^2) hload
  have hcard' : Fintype.card C ≤ 6 * k^2 * (23 * n + 7) := by
    simpa [paperResourceCount_eq] using hcard
  exact hcard'.trans (paper_resource_count_bound n k hn)

/-- A certificate that the topological drawing's graph edges have been
assigned to the triangulation resources with the load bound needed by the
charging argument. Constructing this certificate is the main geometric gap. -/
structure TopologicalChargingCertificate
    {V : Type*} [LinearOrder V] [Fintype V]
    {G : SimpleGraph V} (D : Drawing G) (k : ℕ) where
  quasiplanar : D.IsKQuasiplanar k
  assign : Edge G → Fin (PaperResourceCount (Fintype.card V))
  load_bound : ∀ r : Fin (PaperResourceCount (Fintype.card V)),
    Fintype.card {e : Edge G // assign e = r} ≤ 6 * k^2

/-- The full O(k² n) edge estimate follows formally from a valid
topological charging certificate. The certificate itself is not yet built. -/
theorem edge_count_bound_of_charging_certificate
    {V : Type*} [LinearOrder V] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (D : Drawing G) (k : ℕ)
    (cert : TopologicalChargingCertificate D k)
    (hn : 1 ≤ Fintype.card V) :
    edgeCount G ≤ 180 * k^2 * Fintype.card V := by
  classical
  exact paper_style_bound_from_charging (Fintype.card V) k hn
    cert.assign cert.load_bound

end Topology
end PSS
