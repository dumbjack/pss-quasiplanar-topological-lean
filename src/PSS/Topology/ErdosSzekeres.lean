module

public import PSS.Topology.CrossingOrders
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section

namespace PSS
namespace Topology
namespace TwoOrderCrossingSystem

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V}
variable {D : Drawing G} {α : Type*} [Fintype α]

/-- Dynamic-programming table for the length of the longest decreasing
subsequence ending at an event whose left rank is the current index. -/
def rankTable (S : TwoOrderCrossingSystem D α) : ℕ → α → ℕ
  | 0, _ => 0
  | n + 1, x =>
      if S.leftRank x = n then
        Nat.succ ((Finset.univ.filter
          (fun y => S.leftRank y < n ∧ S.rightRank x < S.rightRank y)).sup
          (rankTable S n))
      else
        rankTable S n x

/-- The Erdos–Szekeres height of an event: the longest decreasing-chain
length ending at that event. -/
def naturalRank (S : TwoOrderCrossingSystem D α) (x : α) : ℕ :=
  rankTable S (S.leftRank x + 1) x

theorem rankTable_stable (S : TwoOrderCrossingSystem D α)
    {n m : ℕ} (x : α) (hnm : n ≤ m) (hx : S.leftRank x < n) :
    rankTable S n x = rankTable S m x := by
  induction hnm with
  | refl => rfl
  | @step m hnm ih =>
      have hxm : S.leftRank x ≠ m :=
        ne_of_lt (lt_of_lt_of_le hx hnm)
      simpa [rankTable, hxm] using ih

/-- The natural rank strictly increases when the two orders are inverted.
This is the key property behind the Erdős–Szekeres decomposition. -/
theorem naturalRank_increases_on_inversion (S : TwoOrderCrossingSystem D α)
    {a b : α}
    (hleft : S.leftRank a < S.leftRank b)
    (hright : S.rightRank b < S.rightRank a) :
    naturalRank S a < naturalRank S b := by
  let m := S.leftRank b
  have ha : naturalRank S a = rankTable S m a := by
    dsimp [naturalRank, m]
    exact rankTable_stable S a (Nat.succ_le_of_lt hleft) (by omega)
  have hmem : a ∈ Finset.univ.filter
      (fun y => S.leftRank y < m ∧ S.rightRank b < S.rightRank y) := by
    simp [m, hleft, hright]
  have hle :
      rankTable S m a ≤
        (Finset.univ.filter
          (fun y => S.leftRank y < m ∧ S.rightRank b < S.rightRank y)).sup
          (rankTable S m) :=
    Finset.le_sup hmem
  have hb : naturalRank S b =
      Nat.succ ((Finset.univ.filter
        (fun y => S.leftRank y < m ∧ S.rightRank b < S.rightRank y)).sup
        (rankTable S m)) := by
    simp [naturalRank, rankTable, m]
  rw [ha, hb]
  exact Nat.lt_succ_of_le hle

theorem same_naturalRank_is_increasing (S : TwoOrderCrossingSystem D α)
    {a b : α}
    (hleft : S.leftRank a < S.leftRank b)
    (hsame : naturalRank S a = naturalRank S b) :
    S.rightRank a < S.rightRank b := by
  have hab : a ≠ b := by
    intro h
    subst b
    exact (lt_irrefl _) hleft
  have hrank_ne : S.rightRank a ≠ S.rightRank b :=
    fun h => hab (S.rightRank_injective h)
  rcases lt_or_gt_of_ne hrank_ne with hright | hright
  · exact hright
  · have hheight := naturalRank_increases_on_inversion S hleft hright
    simp [hsame] at hheight


/-- A decreasing sequence of length k+1 whose final element is x. The
monotonicity is expressed using the natural values of the Fin indices. -/
def HasDecreasingSequenceEndingAt (S : TwoOrderCrossingSystem D α)
    (k : ℕ) (x : α) : Prop :=
  ∃ f : Fin (k + 1) → α,
    Function.Injective f ∧
    f (Fin.last k) = x ∧
    ∀ i j, i.val < j.val →
      S.leftRank (f i) < S.leftRank (f j) ∧
      S.rightRank (f j) < S.rightRank (f i)

/-- Appending a new final element extends a decreasing sequence whenever
the new element is later in the left order and earlier in the right order. -/
theorem append_decreasingSequenceEndingAt (S : TwoOrderCrossingSystem D α)
    {k : ℕ} {y x : α}
    (hseq : S.HasDecreasingSequenceEndingAt k y)
    (hleft : S.leftRank y < S.leftRank x)
    (hright : S.rightRank x < S.rightRank y) :
    S.HasDecreasingSequenceEndingAt (k + 1) x := by
  rcases hseq with ⟨f, hf, hlast, hchain⟩
  let g : Fin (k + 2) → α := fun i =>
    if hi : i.val = k + 1 then x else f ⟨i.val, by omega⟩
  have hg_cast (i0 : Fin (k + 1)) : g i0.castSucc = f i0 := by
    have hne : i0.val ≠ k + 1 := Nat.ne_of_lt i0.isLt
    simp [g, hne]
  have hg_last : g (Fin.last (k + 1)) = x := by
    simp [g]
  have hf_ne_x : ∀ i : Fin (k + 1), f i ≠ x := by
    intro i hEq
    by_cases hlastI : i = Fin.last k
    · subst i
      rw [hlast] at hEq
      have hval : S.leftRank y = S.leftRank x := congrArg S.leftRank hEq
      exact (ne_of_lt hleft) hval
    · have hiLt : i.val < k := by
        have hiBound := i.isLt
        have hiNe : i.val ≠ k := by
          intro hv
          apply hlastI
          exact Fin.ext hv
        omega
      have hprev := hchain i (Fin.last k) hiLt
      have hval : S.leftRank (f i) = S.leftRank x := congrArg S.leftRank hEq
      have hprevL : S.leftRank (f i) < S.leftRank y := by
        simpa [hlast] using hprev.1
      have hlt : S.leftRank (f i) < S.leftRank x := lt_trans hprevL hleft
      exact (ne_of_lt hlt) hval
  have hg_injective : Function.Injective g := by
    intro i j hij
    by_cases hi : i.val = k + 1
    · have hiEq : i = Fin.last (k + 1) := Fin.ext hi
      by_cases hj : j.val = k + 1
      · have hjEq : j = Fin.last (k + 1) := Fin.ext hj
        exact hiEq.trans hjEq.symm
      · have hjLt : j.val < k + 1 := by omega
        let j0 : Fin (k + 1) := ⟨j.val, hjLt⟩
        have hjEq : j = j0.castSucc := Fin.ext rfl
        have hval : x = f j0 := by
          simpa [hiEq, hjEq, hg_last, hg_cast] using hij
        exact False.elim (hf_ne_x j0 hval.symm)
    · have hiLt : i.val < k + 1 := by omega
      let i0 : Fin (k + 1) := ⟨i.val, hiLt⟩
      have hiEq : i = i0.castSucc := Fin.ext rfl
      by_cases hj : j.val = k + 1
      · have hjEq : j = Fin.last (k + 1) := Fin.ext hj
        have hval : f i0 = x := by
          simpa [hiEq, hjEq, hg_cast, hg_last] using hij
        exact False.elim (hf_ne_x i0 hval)
      · have hjLt : j.val < k + 1 := by omega
        let j0 : Fin (k + 1) := ⟨j.val, hjLt⟩
        have hjEq : j = j0.castSucc := Fin.ext rfl
        have hval : f i0 = f j0 := by
          simpa [hiEq, hjEq, hg_cast] using hij
        calc
          i = i0.castSucc := hiEq
          _ = j0.castSucc := congrArg (fun z => z.castSucc) (hf hval)
          _ = j := hjEq.symm
  refine ⟨g, hg_injective, hg_last, ?_⟩
  intro i j hij
  by_cases hj : j.val = k + 1
  · have hjEq : j = Fin.last (k + 1) := Fin.ext hj
    have hijVal : i.val < k + 1 := by
      have h := Fin.lt_def.mp hij
      simpa [hjEq] using h
    by_cases hi : i.val = k
    · have hiEq : i = (Fin.last k).castSucc := Fin.ext hi
      rw [hiEq, hjEq, hg_cast, hlast, hg_last]
      exact ⟨hleft, hright⟩
    · have hiLt : i.val < k := by omega
      let i0 : Fin (k + 1) := ⟨i.val, by omega⟩
      have hiEq : i = i0.castSucc := Fin.ext rfl
      have hprev := hchain i0 (Fin.last k) hiLt
      have hprevL : S.leftRank (f i0) < S.leftRank y := by
        simpa [hlast] using hprev.1
      have hprevR : S.rightRank y < S.rightRank (f i0) := by
        simpa [hlast] using hprev.2
      rw [hiEq, hjEq, hg_cast, hg_last]
      exact ⟨lt_trans hprevL hleft, lt_trans hright hprevR⟩
  · have hjLt : j.val < k + 1 := by omega
    let j0 : Fin (k + 1) := ⟨j.val, hjLt⟩
    have hjEq : j = j0.castSucc := Fin.ext rfl
    have hijVal : i.val < j0.val := by
      simpa [hjEq] using Fin.lt_def.mp hij
    have hiLt : i.val < k + 1 := lt_trans hijVal j0.isLt
    let i0 : Fin (k + 1) := ⟨i.val, hiLt⟩
    have hiEq : i = i0.castSucc := Fin.ext rfl
    have hprev := hchain i0 j0 (by simpa [i0, j0] using hijVal)
    rw [hiEq, hjEq, hg_cast, hg_cast]
    exact hprev


/-- The recurrence defining the natural rank at x. -/
theorem naturalRank_eq_succ_sup (S : TwoOrderCrossingSystem D α) (x : α) :
    naturalRank S x =
      Nat.succ ((Finset.univ.filter
        (fun y => S.leftRank y < S.leftRank x ∧
          S.rightRank x < S.rightRank y)).sup
        (rankTable S (S.leftRank x))) := by
  simp [naturalRank, rankTable]

/-- If the dynamic-programming rank of x is at least k+1, there is a
decreasing sequence of length k+1 ending at x. -/
theorem decreasingSequence_of_rank_ge (S : TwoOrderCrossingSystem D α) :
    ∀ k (x : α), k + 1 ≤ naturalRank S x →
      S.HasDecreasingSequenceEndingAt k x := by
  intro k
  induction k with
  | zero =>
      intro x hx
      refine ⟨fun _ => x, ?_, ?_, ?_⟩
      · intro i j hij
        apply Fin.ext
        omega
      · simp
      · intro i j hij
        omega
  | succ k ih =>
      intro x hx
      rw [naturalRank_eq_succ_sup] at hx
      let T := Finset.univ.filter
        (fun y => S.leftRank y < S.leftRank x ∧
          S.rightRank x < S.rightRank y)
      have hx' : Nat.succ (k + 1) ≤
          Nat.succ (T.sup (rankTable S (S.leftRank x))) := by
        simpa [T] using hx
      have hsup : k + 1 ≤ T.sup (rankTable S (S.leftRank x)) :=
        Nat.succ_le_succ_iff.mp hx'
      obtain ⟨y, hy, hle⟩ :=
        (Finset.le_sup_iff (s := T)
          (f := rankTable S (S.leftRank x)) (by simp)).mp hsup
      have hy' : S.leftRank y < S.leftRank x ∧
          S.rightRank x < S.rightRank y := by
        simpa [T] using hy
      have hstable : naturalRank S y =
          rankTable S (S.leftRank x) y := by
        exact rankTable_stable S y (Nat.succ_le_of_lt hy'.1) (by omega)
      have hrank_y : k + 1 ≤ naturalRank S y := by
        rw [hstable]
        exact hle
      have hseq := ih y hrank_y
      exact append_decreasingSequenceEndingAt S hseq hy'.1 hy'.2

/-- If there is no decreasing sequence of length k, every natural rank is
strictly below k. -/
theorem naturalRank_lt_of_no_decreasingSequence (S : TwoOrderCrossingSystem D α)
    {k : ℕ} (hk : 1 ≤ k) (hno : ¬ S.HasDecreasingSequence k) (x : α) :
    naturalRank S x < k := by
  by_contra hlt
  have hle : k ≤ naturalRank S x := by omega
  have hseq := S.decreasingSequence_of_rank_ge (k - 1) x (by omega)
  have hseq' : S.HasDecreasingSequence k := by
    rcases hseq with ⟨f, hf, hlast, hchain⟩
    refine ⟨fun i => f (Fin.cast (Nat.sub_add_cancel hk).symm i), ?_, ?_⟩
    · intro i j hij
      have hcast : Fin.cast (Nat.sub_add_cancel hk).symm i =
          Fin.cast (Nat.sub_add_cancel hk).symm j := hf hij
      apply Fin.ext
      simpa using congrArg Fin.val hcast
    · intro i j hij
      have hij' : (Fin.cast (Nat.sub_add_cancel hk).symm i).val <
          (Fin.cast (Nat.sub_add_cancel hk).symm j).val := by
        simpa using Fin.lt_def.mp hij
      exact hchain _ _ hij'
  exact hno hseq'

/-- The dynamic-programming rank itself supplies the abstract
Erdős–Szekeres decomposition whenever length-k decreasing sequences are
forbidden. -/
def naturalESDecomposition (S : TwoOrderCrossingSystem D α)
    (k : ℕ) (hk : 1 ≤ k) (hno : ¬ S.HasDecreasingSequence k) :
    S.ESDecomposition k where
  height := fun x =>
    ⟨S.naturalRank x, S.naturalRank_lt_of_no_decreasingSequence hk hno x⟩
  height_increases_on_inversion := by
    intro a b hleft hright
    apply Fin.lt_def.mpr
    exact S.naturalRank_increases_on_inversion hleft hright


/-- For a k-quasiplanar drawing, any two-order crossing-event system
satisfying the order-swap property has a natural Erdős–Szekeres
decomposition into k increasing levels. -/
def naturalESDecomposition_of_quasiplanar (S : TwoOrderCrossingSystem D α)
    {k : ℕ} (hk : 1 ≤ k) (hQ : D.IsKQuasiplanar k) :
    S.ESDecomposition k :=
  S.naturalESDecomposition k hk (S.no_decreasing_sequence_of_quasiplanar hQ)

end TwoOrderCrossingSystem
end Topology
end PSS
