module

public import Mathlib.Order.Hom.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Fin.Basic

@[expose] public section

namespace PSS.Topology

/-- Consecutive intervals of a strictly ordered cut traversal do not overlap
in their interiors. Adjacent gaps may share exactly one boundary event. -/
theorem ordered_gap_disjoint {m : ℕ} (p : Fin (m+2) ↪o ℝ)
    (i j : Fin (m+1)) (h : i ≠ j) :
    p i.succ ≤ p j.castSucc ∨ p j.succ ≤ p i.castSucc := by
  have hval : i.val ≠ j.val := fun hv => h (Fin.ext hv)
  by_cases hij : i.val < j.val
  · left
    apply p.monotone
    change i.val + 1 ≤ j.val
    omega
  · right
    apply p.monotone
    change j.val + 1 ≤ i.val
    omega

/-- A left endpoint uniquely identifies its consecutive gap on one edge. -/
theorem ordered_gap_entry_injective {m : ℕ} (p : Fin (m+2) ↪o ℝ) :
    Function.Injective (fun i : Fin (m+1) => p i.castSucc) := by
  intro i j h
  have h' := p.injective h
  apply Fin.ext
  exact congrArg (fun k : Fin (m+2) => k.val) h'

/-- The analogous result for right endpoints. -/
theorem ordered_gap_exit_injective {m : ℕ} (p : Fin (m+2) ↪o ℝ) :
    Function.Injective (fun i : Fin (m+1) => p i.succ) := by
  intro i j h
  have h' := p.injective h
  apply Fin.ext
  have hv := congrArg Fin.val h'
  change i.val + 1 = j.val + 1 at hv
  omega

/-- Gap indices on different edges are dependent pairs, not just natural numbers.
Equality of the edge and the entry parameter determines the entire pair. -/
theorem sigma_gap_entry_injective {E : Type*} (m : E → ℕ)
    (p : ∀ e, Fin (m e+2) ↪o ℝ) :
    Function.Injective (fun g : Σ e, Fin (m e+1) => (g.1, p g.1 g.2.castSucc)) := by
  rintro ⟨e,i⟩ ⟨f,j⟩ h
  have he : e = f := congrArg Prod.fst h
  subst f
  have hp : p e i.castSucc = p e j.castSucc := congrArg Prod.snd h
  have hij := ordered_gap_entry_injective (p e) hp
  subst j
  rfl

theorem sigma_gap_exit_injective {E : Type*} (m : E → ℕ)
    (p : ∀ e, Fin (m e+2) ↪o ℝ) :
    Function.Injective (fun g : Σ e, Fin (m e+1) => (g.1, p g.1 g.2.succ)) := by
  rintro ⟨e,i⟩ ⟨f,j⟩ h
  have he : e = f := congrArg Prod.fst h
  subst f
  have hp : p e i.succ = p e j.succ := congrArg Prod.snd h
  have hij := ordered_gap_exit_injective (p e) hp
  subst j
  rfl

theorem sigma_gap_disjoint {E : Type*} (m : E → ℕ)
    (p : ∀ e, Fin (m e+2) ↪o ℝ)
    (x y : Σ e, Fin (m e+1)) (h : x ≠ y) (he : x.1 = y.1) :
    p x.1 x.2.succ ≤ p y.1 y.2.castSucc ∨
      p y.1 y.2.succ ≤ p x.1 x.2.castSucc := by
  rcases x with ⟨e,i⟩
  rcases y with ⟨f,j⟩
  change e = f at he
  subst f
  apply ordered_gap_disjoint
  change i ≠ j
  intro hij
  subst j
  exact h rfl

end PSS.Topology

#print axioms PSS.Topology.ordered_gap_disjoint
#print axioms PSS.Topology.ordered_gap_entry_injective
#print axioms PSS.Topology.ordered_gap_exit_injective
#print axioms PSS.Topology.sigma_gap_entry_injective
#print axioms PSS.Topology.sigma_gap_exit_injective
#print axioms PSS.Topology.sigma_gap_disjoint
