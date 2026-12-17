module

public import PSS.Topology.TrajectoryCrossingOrder
public import PSS.Topology.TrianglePairCharging

@[expose] public section

noncomputable section
namespace PSS.Topology

namespace TrajPath

variable {Side : Type*}

/-- Predicate asserting that a trajectory starts with a non-apex step in
direction `d` (`false` = left side `AC`, `true` = right side `BC`). -/
def TakesDir (d : Bool) : TrajPath Side → Prop
  | step _ _ d' _ => d' = d
  | apex _ _ => False

/-- The continuation trajectory after the first step (defaulting to itself
on `apex`). -/
def tailOrSelf : TrajPath Side → TrajPath Side
  | step _ _ _ next => next
  | apex s p => apex s p

/-- Order preservation along a fixed exit direction `d`: prepending the same
step code (`0` for `false`, `2` for `true`) strictly preserves `TrajKey` order. -/
theorem key_lt_iff_tail_lt_of_takesDir {d : Bool} {p q : TrajPath Side}
    (hp : p.TakesDir d) (hq : q.TakesDir d) :
    p.key < q.key ↔ p.tailOrSelf.key < q.tailOrSelf.key := by
  cases p with
  | apex _ _ => exact False.elim hp
  | step s₁ pos₁ d₁ n₁ =>
    cases q with
    | apex _ _ => exact False.elim hq
    | step s₂ pos₂ d₂ n₂ =>
      simp only [TakesDir] at hp hq
      subst hp hq
      cases d₂ <;> simp only [key, tailOrSelf] <;> exact TrajKey.cons_lt_cons_iff

/-- All curves taking the left exit (`d = false`, code `0`) form an **initial
segment** in the `TrajKey` order. -/
theorem takesDir_false_initial {p q : TrajPath Side}
    (hp : p.TakesDir false) (hqp : q.key < p.key) :
    q.TakesDir false := by
  cases p with
  | apex _ _ => exact False.elim hp
  | step s₁ pos₁ d₁ n₁ =>
    simp only [TakesDir] at hp
    subst hp
    cases q with
    | apex s₂ pos₂ =>
      simp only [key] at hqp
      exact False.elim (TrajKey.lt_asymm
        (TrajKey.cons_lt_of_head_lt (show (0 : Fin 3) < 1 by decide) _ _ _ _) hqp)
    | step s₂ pos₂ d₂ n₂ =>
      cases d₂ with
      | false => rfl
      | true =>
        simp only [key] at hqp
        exact False.elim (TrajKey.lt_asymm
          (TrajKey.cons_lt_of_head_lt (show (0 : Fin 3) < 2 by decide) _ _ _ _) hqp)

/-- All curves taking the right exit (`d = true`, code `2`) form a **final
segment** in the `TrajKey` order. -/
theorem takesDir_true_final {p q : TrajPath Side}
    (hp : p.TakesDir true) (hpq : p.key < q.key) :
    q.TakesDir true := by
  cases p with
  | apex _ _ => exact False.elim hp
  | step s₁ pos₁ d₁ n₁ =>
    simp only [TakesDir] at hp
    subst hp
    cases q with
    | apex s₂ pos₂ =>
      simp only [key] at hpq
      exact False.elim (TrajKey.lt_asymm
        (TrajKey.cons_lt_of_head_lt (show (1 : Fin 3) < 2 by decide) _ _ _ _) hpq)
    | step s₂ pos₂ d₂ n₂ =>
      cases d₂ with
      | true => rfl
      | false =>
        simp only [key] at hpq
        exact False.elim (TrajKey.lt_asymm
          (TrajKey.cons_lt_of_head_lt (show (0 : Fin 3) < 2 by decide) _ _ _ _) hpq)

end TrajPath

namespace TwoSidedTrajectorySystem

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V}
variable {D : Drawing G} {Side α β : Type*} [Fintype α] [Fintype β]

/-- On the subset of events taking the left exit (`d = false`), the `rightRank`
order is downward-closed (an initial segment). -/
theorem rightRank_initial_of_takesDir_false
    (S : TwoSidedTrajectorySystem D Side α) (F : Finset α)
    (hF : ∀ x, x ∈ F ↔ (S.rightPath x).TakesDir false) :
    ∀ x ∈ F, ∀ y, S.toTwoOrderCrossingSystem.rightRank y <
      S.toTwoOrderCrossingSystem.rightRank x → y ∈ F := by
  intro x hx y hyx
  have hkey : (S.rightPath y).key < (S.rightPath x).key :=
    (rankOfKey_lt_iff _ S.rightKey_injective).mp hyx
  exact (hF y).mpr (TrajPath.takesDir_false_initial ((hF x).mp hx) hkey)

/-- On the subset of events taking the right exit (`d = true`), the `rightRank`
order is upward-closed (a final segment). -/
theorem rightRank_final_of_takesDir_true
    (S : TwoSidedTrajectorySystem D Side α) (F : Finset α)
    (hF : ∀ x, x ∈ F ↔ (S.rightPath x).TakesDir true) :
    ∀ x ∈ F, ∀ y, S.toTwoOrderCrossingSystem.rightRank x <
      S.toTwoOrderCrossingSystem.rightRank y → y ∈ F := by
  intro x hx y hxy
  have hkey : (S.rightPath x).key < (S.rightPath y).key :=
    (rankOfKey_lt_iff _ S.rightKey_injective).mp hxy
  exact (hF y).mpr (TrajPath.takesDir_true_final ((hF x).mp hx) hkey)

/-- On the subset of events taking the left exit (`d = false`), the `leftRank`
order is downward-closed (an initial segment). -/
theorem leftRank_initial_of_takesDir_false
    (S : TwoSidedTrajectorySystem D Side α) (F : Finset α)
    (hF : ∀ x, x ∈ F ↔ (S.leftPath x).TakesDir false) :
    ∀ x ∈ F, ∀ y, S.toTwoOrderCrossingSystem.leftRank y <
      S.toTwoOrderCrossingSystem.leftRank x → y ∈ F := by
  intro x hx y hyx
  have hkey : (S.leftPath y).key < (S.leftPath x).key :=
    (rankOfKey_lt_iff _ S.leftKey_injective).mp hyx
  exact (hF y).mpr (TrajPath.takesDir_false_initial ((hF x).mp hx) hkey)

/-- On the subset of events taking the right exit (`d = true`), the `leftRank`
order is upward-closed (a final segment). -/
theorem leftRank_final_of_takesDir_true
    (S : TwoSidedTrajectorySystem D Side α) (F : Finset α)
    (hF : ∀ x, x ∈ F ↔ (S.leftPath x).TakesDir true) :
    ∀ x ∈ F, ∀ y, S.toTwoOrderCrossingSystem.leftRank x <
      S.toTwoOrderCrossingSystem.leftRank y → y ∈ F := by
  intro x hx y hxy
  have hkey : (S.leftPath x).key < (S.leftPath y).key :=
    (rankOfKey_lt_iff _ S.leftKey_injective).mp hxy
  exact (hF y).mpr (TrajPath.takesDir_true_final ((hF x).mp hx) hkey)

/-- If every event `x ∈ F` continues along `rightPath` in direction `d` to
`equiv x ∈ H` in `U`, then `rightRank` order on `F` agrees strictly with
`rightRank` order on `H`. -/
theorem rightRank_iff_of_continuation
    (S : TwoSidedTrajectorySystem D Side α)
    (U : TwoSidedTrajectorySystem D Side β)
    (F : Finset α) (H : Finset β)
    (e : {x // x ∈ F} ≃ {y // y ∈ H})
    (d : Bool)
    (hdir : ∀ a : {x // x ∈ F}, (S.rightPath a.1).TakesDir d)
    (hcont : ∀ a : {x // x ∈ F}, (S.rightPath a.1).tailOrSelf = U.rightPath (e a).1) :
    ∀ a b : {x // x ∈ F},
      S.toTwoOrderCrossingSystem.rightRank a.1 < S.toTwoOrderCrossingSystem.rightRank b.1 ↔
      U.toTwoOrderCrossingSystem.rightRank (e a).1 < U.toTwoOrderCrossingSystem.rightRank (e b).1 := by
  intro a b
  rw [show S.toTwoOrderCrossingSystem.rightRank a.1 < S.toTwoOrderCrossingSystem.rightRank b.1 ↔
        (S.rightPath a.1).key < (S.rightPath b.1).key from
        rankOfKey_lt_iff _ S.rightKey_injective,
      show U.toTwoOrderCrossingSystem.rightRank (e a).1 < U.toTwoOrderCrossingSystem.rightRank (e b).1 ↔
        (U.rightPath (e a).1).key < (U.rightPath (e b).1).key from
        rankOfKey_lt_iff _ U.rightKey_injective]
  rw [TrajPath.key_lt_iff_tail_lt_of_takesDir (hdir a) (hdir b), hcont a, hcont b]

/-- Symmetric order-agreement theorem for `leftRank` along a backward
continuation in direction `d`. -/
theorem leftRank_iff_of_continuation
    (S : TwoSidedTrajectorySystem D Side α)
    (U : TwoSidedTrajectorySystem D Side β)
    (F : Finset α) (H : Finset β)
    (e : {x // x ∈ F} ≃ {y // y ∈ H})
    (d : Bool)
    (hdir : ∀ a : {x // x ∈ F}, (S.leftPath a.1).TakesDir d)
    (hcont : ∀ a : {x // x ∈ F}, (S.leftPath a.1).tailOrSelf = U.leftPath (e a).1) :
    ∀ a b : {x // x ∈ F},
      S.toTwoOrderCrossingSystem.leftRank a.1 < S.toTwoOrderCrossingSystem.leftRank b.1 ↔
      U.toTwoOrderCrossingSystem.leftRank (e a).1 < U.toTwoOrderCrossingSystem.leftRank (e b).1 := by
  intro a b
  rw [show S.toTwoOrderCrossingSystem.leftRank a.1 < S.toTwoOrderCrossingSystem.leftRank b.1 ↔
        (S.leftPath a.1).key < (S.leftPath b.1).key from
        rankOfKey_lt_iff _ S.leftKey_injective,
      show U.toTwoOrderCrossingSystem.leftRank (e a).1 < U.toTwoOrderCrossingSystem.leftRank (e b).1 ↔
        (U.leftPath (e a).1).key < (U.leftPath (e b).1).key from
        rankOfKey_lt_iff _ U.leftKey_injective]
  rw [TrajPath.key_lt_iff_tail_lt_of_takesDir (hdir a) (hdir b), hcont a, hcont b]

/-- Case A of Lemma 2.6 (`SidePairData.PaperPairCondition`): if `F` is the
left-exit subset of `S.leftPath` and `H` is the left-exit subset of `U.rightPath`,
then `PaperPairCondition` holds unconditionally. -/
theorem paperPairCondition_caseA
    (S : TwoSidedTrajectorySystem D Side α)
    (U : TwoSidedTrajectorySystem D Side β)
    (P : SidePairData S.toTwoOrderCrossingSystem U.toTwoOrderCrossingSystem)
    (hF : ∀ x, x ∈ P.F ↔ (S.leftPath x).TakesDir false)
    (hH : ∀ y, y ∈ P.H ↔ (U.rightPath y).TakesDir false) :
    P.PaperPairCondition :=
  Or.inl ⟨S.leftRank_initial_of_takesDir_false P.F hF,
          U.rightRank_initial_of_takesDir_false P.H hH⟩

/-- Case B of Lemma 2.6 (`SidePairData.PaperPairCondition`): if `F` is the
right-exit subset of `S.leftPath` and `H` is the right-exit subset of `U.rightPath`,
then `PaperPairCondition` holds unconditionally. -/
theorem paperPairCondition_caseB
    (S : TwoSidedTrajectorySystem D Side α)
    (U : TwoSidedTrajectorySystem D Side β)
    (P : SidePairData S.toTwoOrderCrossingSystem U.toTwoOrderCrossingSystem)
    (hF : ∀ x, x ∈ P.F ↔ (S.leftPath x).TakesDir true)
    (hH : ∀ y, y ∈ P.H ↔ (U.rightPath y).TakesDir true) :
    P.PaperPairCondition :=
  Or.inr ⟨S.leftRank_final_of_takesDir_true P.F hF, by
    intro x hx y hynot
    have hxy : ¬ (U.toTwoOrderCrossingSystem.rightRank x <
        U.toTwoOrderCrossingSystem.rightRank y) :=
      fun h => hynot (U.rightRank_final_of_takesDir_true P.H hH x hx y h)
    have hne : x ≠ y := fun h => hynot (h ▸ hx)
    have hrne : U.toTwoOrderCrossingSystem.rightRank x ≠
        U.toTwoOrderCrossingSystem.rightRank y :=
      fun h => hne (U.toTwoOrderCrossingSystem.rightRank_injective h)
    exact lt_of_le_of_ne (le_of_not_gt hxy) hrne.symm⟩

end TwoSidedTrajectorySystem
end PSS.Topology
