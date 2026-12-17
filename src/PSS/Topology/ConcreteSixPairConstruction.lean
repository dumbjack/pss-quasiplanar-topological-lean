module

public import PSS.Topology.ActualFaceSixPairBridge
public import PSS.Topology.ActualPassagePairBundle

@[expose] public section

namespace PSS.Topology.ConcreteSixPairConstruction

open PSS.Topology
open PSS.Topology.ActualSideOrderAgreement
open PSS.Topology.ActualPassagePairBundle

section DirectionPartitions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Construct a `DirectionPartition` from a non-strict threshold `split`:
elements with `rank x ≤ split` go left (`false`), and `split < rank x` go right (`true`). -/
def DirectionPartition.ofThreshold (rank : α → ℕ) (split : ℕ) :
    DirectionPartition α rank where
  leftSet := Finset.univ.filter fun x => rank x ≤ split
  rightSet := Finset.univ.filter fun x => split < rank x
  dirOf := fun x => decide (split < rank x)
  disjoint := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxL hxR
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxL hxR
    omega
  union_eq_univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  left_initial := by
    intro x y hy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    omega
  right_final := by
    intro x y hx hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    omega
  mem_left_of_dir := by
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not, not_lt]
  mem_right_of_dir := by
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]

/-- Construct a `DirectionPartition` from a strict threshold `split`:
elements with `rank x < split` go left (`false`), and `split ≤ rank x` go right (`true`). -/
def DirectionPartition.ofStrictThreshold (rank : α → ℕ) (split : ℕ) :
    DirectionPartition α rank where
  leftSet := Finset.univ.filter fun x => rank x < split
  rightSet := Finset.univ.filter fun x => split ≤ rank x
  dirOf := fun x => decide (split ≤ rank x)
  disjoint := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxL hxR
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxL hxR
    omega
  union_eq_univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  left_initial := by
    intro x y hy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    omega
  right_final := by
    intro x y hx hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    omega
  mem_left_of_dir := by
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not, not_le]
  mem_right_of_dir := by
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]

/-- Monotonicity of threshold partitions: increasing the threshold enlarges `leftSet`
and shrinks `rightSet`. -/
theorem DirectionPartition.ofThreshold_left_subset_of_le
    (rank : α → ℕ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    (DirectionPartition.ofThreshold rank s₁).leftSet ⊆
        (DirectionPartition.ofThreshold rank s₂).leftSet ∧
      (DirectionPartition.ofThreshold rank s₂).rightSet ⊆
        (DirectionPartition.ofThreshold rank s₁).rightSet := by
  constructor
  · intro x hx
    simp only [DirectionPartition.ofThreshold, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx ⊢
    omega
  · intro x hx
    simp only [DirectionPartition.ofThreshold, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx ⊢
    omega

/-- The cardinalities of `leftSet` and `rightSet` in `ofThreshold` sum to `Fintype.card α`. -/
theorem DirectionPartition.ofThreshold_card_add_eq (rank : α → ℕ) (split : ℕ) :
    (DirectionPartition.ofThreshold rank split).leftSet.card +
        (DirectionPartition.ofThreshold rank split).rightSet.card =
      Fintype.card α :=
  (DirectionPartition.ofThreshold rank split).card_add_eq

/-- When `M` is an upper bound on `rank`, `ofThreshold rank M` places every element
in `leftSet` and leaves `rightSet` empty. -/
theorem DirectionPartition.all_left (rank : α → ℕ) {M : ℕ} (hmax : ∀ x, rank x ≤ M) :
    (DirectionPartition.ofThreshold rank M).leftSet = Finset.univ ∧
      (DirectionPartition.ofThreshold rank M).rightSet = ∅ := by
  constructor
  · ext x
    simp only [DirectionPartition.ofThreshold, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact hmax x
  · exact Finset.filter_eq_empty_iff.mpr fun x _ => not_lt.mpr (hmax x)

/-- Construct a `DirectionPartition` from any boolean direction assignment that is
monotone with respect to strict increases in `rank`. -/
def DirectionPartition.of_monotone_bool (rank : α → ℕ) (dirOf : α → Bool)
    (hmono : ∀ x y, rank x < rank y → dirOf x = true → dirOf y = true) :
    DirectionPartition α rank where
  leftSet := Finset.univ.filter fun x => dirOf x = false
  rightSet := Finset.univ.filter fun x => dirOf x = true
  dirOf := dirOf
  disjoint := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxL hxR
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxL hxR
    rw [hxL] at hxR
    cases hxR
  union_eq_univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases dirOf x <;> simp
  left_initial := by
    intro x y hx hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    cases hy : dirOf y with
    | false => rfl
    | true =>
      have hx' := hmono y x hxy hy
      rw [hx] at hx'
      cases hx'
  right_final := by
    intro x y hx hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hmono x y hxy hx
  mem_left_of_dir := by
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  mem_right_of_dir := by
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- A lower-threshold filter `{x | rank x ≤ split}` is an initial segment. -/
theorem isInitial_of_rank_le (rank : α → ℕ) (split : ℕ) :
    IsInitialSegment rank (Finset.univ.filter fun x => rank x ≤ split) := by
  intro x y hy hxy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  omega

/-- An upper-threshold filter `{x | split ≤ rank x}` is a final segment. -/
theorem isFinal_of_rank_ge (rank : α → ℕ) (split : ℕ) :
    IsFinalSegment rank (Finset.univ.filter fun x => split ≤ rank x) := by
  intro x y hx hxy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  omega

/-- A lower-threshold filter satisfies `PaperPairCondition`. -/
theorem paperPairCondition_of_threshold (rank : α → ℕ) (split : ℕ) :
    PaperPairCondition rank (Finset.univ.filter fun x => rank x ≤ split) :=
  Or.inl (isInitial_of_rank_le rank split)

end DirectionPartitions

section UniformSixPairSpec

/-- Uniform concrete `FaceSixPairSpec` on `Fin n` across all three sides of a face,
using the identity rank and key and a shared non-strict threshold `split`. -/
def FaceSixPairSpec.ofUniformThreshold (n split : ℕ) : FaceSixPairSpec where
  sideEvent := fun _ => Fin n
  fintypeSide := fun _ => inferInstance
  decEqSide := fun _ => inferInstance
  rank := fun _ x => x.val
  partition := fun _ => DirectionPartition.ofThreshold (fun x : Fin n => x.val) split
  key := fun _ x => x.val
  key_strictMono := by
    intro _ x y
    rfl
  dIn := fun _ => false
  dOut := fun _ => false
  equiv := fun _ => Equiv.refl _
  key_equiv := by
    intro _ _
    rfl

/-- Every side-direction subset of `FaceSixPairSpec.ofUniformThreshold n split`
satisfies `PaperPairCondition`. -/
theorem FaceSixPairSpec.ofUniformThreshold_paperPairCondition
    (n split : ℕ) (s : Fin 3) (d : Bool) :
    let spec := FaceSixPairSpec.ofUniformThreshold n split
    PaperPairCondition (spec.rank s) (spec.sideDirFinset s d) :=
  (FaceSixPairSpec.ofUniformThreshold n split).sideDirFinset_paperPairCondition s d

/-- Every side-direction subset of `FaceSixPairSpec.ofUniformThreshold n split`
has at most one adjacent switch. -/
theorem FaceSixPairSpec.ofUniformThreshold_switch_bound
    (n split : ℕ) (s : Fin 3) (d : Bool) :
    let spec := FaceSixPairSpec.ofUniformThreshold n split
    letI : DecidablePred (fun i : Fin n => i ∈ spec.sideDirFinset s d) := Classical.decPred _
    adjacentSwitchCount (fun i : Fin n => i ∈ spec.sideDirFinset s d) ≤ 1 := by
  classical
  convert switch_count_le_one_of_paperPairCondition
    (fun x : Fin n => x.val)
    (fun _ _ h => h)
    ((FaceSixPairSpec.ofUniformThreshold n split).sideDirFinset s d)
    (FaceSixPairSpec.ofUniformThreshold_paperPairCondition n split s d) using 2
  rfl

end UniformSixPairSpec

end PSS.Topology.ConcreteSixPairConstruction
