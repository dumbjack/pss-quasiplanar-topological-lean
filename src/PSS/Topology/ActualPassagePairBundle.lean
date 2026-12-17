module

public import PSS.Topology.ActualSideOrderAgreement
public import PSS.Topology.PairResourcesAssembly

@[expose] public section

namespace PSS.Topology.ActualPassagePairBundle

open PSS.Topology
open PSS.Topology.ActualSideOrderAgreement

structure DirectionPartition (α : Type*) [Fintype α] [DecidableEq α] (rank : α → ℕ) where
  leftSet : Finset α
  rightSet : Finset α
  dirOf : α → Bool
  disjoint : Disjoint leftSet rightSet
  union_eq_univ : leftSet ∪ rightSet = Finset.univ
  left_initial : IsInitialSegment rank leftSet
  right_final : IsFinalSegment rank rightSet
  mem_left_of_dir : ∀ x, x ∈ leftSet ↔ dirOf x = false
  mem_right_of_dir : ∀ x, x ∈ rightSet ↔ dirOf x = true

namespace DirectionPartition

variable {α : Type*} [Fintype α] [DecidableEq α] {rank : α → ℕ}
variable (P : DirectionPartition α rank)

theorem mem_left_iff (x : α) : x ∈ P.leftSet ↔ P.dirOf x = false := P.mem_left_of_dir x
theorem mem_right_iff (x : α) : x ∈ P.rightSet ↔ P.dirOf x = true := P.mem_right_of_dir x

theorem mem_left_iff_not_mem_right (x : α) : x ∈ P.leftSet ↔ x ∉ P.rightSet := by
  constructor
  · intro hx hxr; exact Finset.disjoint_left.mp P.disjoint hx hxr
  · intro hnot
    have huniv : x ∈ P.leftSet ∪ P.rightSet := by rw [P.union_eq_univ]; exact Finset.mem_univ x
    rcases Finset.mem_union.mp huniv with hxl | hxr
    · exact hxl
    · exact False.elim (hnot hxr)

theorem mem_right_iff_not_mem_left (x : α) : x ∈ P.rightSet ↔ x ∉ P.leftSet := by
  constructor
  · intro hx hxl; exact Finset.disjoint_right.mp P.disjoint hx hxl
  · intro hnot
    have huniv : x ∈ P.leftSet ∪ P.rightSet := by rw [P.union_eq_univ]; exact Finset.mem_univ x
    rcases Finset.mem_union.mp huniv with hxl | hxr
    · exact False.elim (hnot hxl)
    · exact hxr

theorem card_add_eq : P.leftSet.card + P.rightSet.card = Fintype.card α := by
  rw [← Finset.card_union_of_disjoint P.disjoint, P.union_eq_univ, Finset.card_univ]

theorem paperPairCondition_left : PaperPairCondition rank P.leftSet := Or.inl P.left_initial
theorem paperPairCondition_right : PaperPairCondition rank P.rightSet := Or.inr P.right_final

theorem rank_lt_of_mem_left_mem_right {x y : α} (hx : x ∈ P.leftSet) (hy : y ∈ P.rightSet)
    (hinj : Function.Injective rank) :
    rank x < rank y := by
  by_contra h
  push Not at h
  rcases Nat.lt_or_eq_of_le h with hlt | heq
  · exact Finset.disjoint_left.mp P.disjoint (P.left_initial hx hlt) hy
  · exact Finset.disjoint_left.mp P.disjoint ((hinj heq) ▸ hx) hy

theorem max_left_lt_min_right (hL : P.leftSet.Nonempty) (hR : P.rightSet.Nonempty)
    (hinj : Function.Injective rank) :
    (P.leftSet.image rank).max' (hL.image rank) <
      (P.rightSet.image rank).min' (hR.image rank) := by
  have hx_mem := Finset.max'_mem (P.leftSet.image rank) (hL.image rank)
  have hy_mem := Finset.min'_mem (P.rightSet.image rank) (hR.image rank)
  rcases Finset.mem_image.mp hx_mem with ⟨x, hx, hrx⟩
  rcases Finset.mem_image.mp hy_mem with ⟨y, hy, hry⟩
  rw [← hrx, ← hry]
  exact P.rank_lt_of_mem_left_mem_right hx hy hinj

theorem exists_unique_split_rank (hL : P.leftSet.Nonempty) (_hR : P.rightSet.Nonempty)
    (hinj : Function.Injective rank) :
    ∃! m : ℕ,
      (∃ x ∈ P.leftSet, rank x = m) ∧
      (∀ x, x ∈ P.leftSet ↔ rank x ≤ m) ∧
      (∀ x, x ∈ P.rightSet ↔ m < rank x) := by
  let m : ℕ := (P.leftSet.image rank).max' (hL.image rank)
  have hm_wit : ∃ x ∈ P.leftSet, rank x = m :=
    Finset.mem_image.mp (Finset.max'_mem (P.leftSet.image rank) (hL.image rank))
  have hm_left : ∀ x, x ∈ P.leftSet ↔ rank x ≤ m := by
    intro x
    constructor
    · intro hx; exact Finset.le_max' _ _ (Finset.mem_image_of_mem rank hx)
    · intro hle
      rcases hm_wit with ⟨y, hy, hry⟩
      rcases Nat.lt_or_eq_of_le (hry.symm ▸ hle) with hlt | heq
      · exact P.left_initial hy hlt
      · exact (hinj heq) ▸ hy
  have hm_right : ∀ x, x ∈ P.rightSet ↔ m < rank x := by
    intro x; rw [P.mem_right_iff_not_mem_left, hm_left]; omega
  refine ⟨m, ⟨hm_wit, hm_left, hm_right⟩, ?_⟩
  rintro m' ⟨⟨x', hx', hrx'⟩, hm'_left, _⟩
  have h1 : m' ≤ m := hrx' ▸ (hm_left x').mp hx'
  rcases hm_wit with ⟨x, hx, hrx⟩
  have h2 : m ≤ m' := hrx ▸ (hm'_left x).mp hx
  exact le_antisymm h1 h2

end DirectionPartition

structure FaceSixPairSpec where
  sideEvent : Fin 3 → Type*
  [fintypeSide : ∀ s : Fin 3, Fintype (sideEvent s)]
  [decEqSide : ∀ s : Fin 3, DecidableEq (sideEvent s)]
  rank : ∀ s : Fin 3, sideEvent s → ℕ
  partition : ∀ s : Fin 3, DirectionPartition (sideEvent s) (rank s)
  key : ∀ s : Fin 3, sideEvent s → ℕ
  key_strictMono : ∀ s x y, rank s x < rank s y ↔ key s x < key s y
  dIn : Fin 6 → Bool
  dOut : Fin 6 → Bool
  equiv : ∀ i : Fin 6,
    { x : sideEvent (triangleInSide i) //
      (partition (triangleInSide i)).dirOf x = dIn i } ≃
    { y : sideEvent (triangleOutSide i) //
      (partition (triangleOutSide i)).dirOf y = dOut i }
  key_equiv : ∀ (i : Fin 6)
    (x : { x : sideEvent (triangleInSide i) //
      (partition (triangleInSide i)).dirOf x = dIn i }),
    key (triangleOutSide i) (equiv i x).1 = key (triangleInSide i) x.1

attribute [instance] FaceSixPairSpec.fintypeSide FaceSixPairSpec.decEqSide

namespace FaceSixPairSpec

variable (F : FaceSixPairSpec)

def sideDirFinset (s : Fin 3) (d : Bool) : Finset (F.sideEvent s) :=
  Finset.univ.filter fun x => (F.partition s).dirOf x = d

theorem sideDirFinset_false_eq_left (s : Fin 3) :
    F.sideDirFinset s false = (F.partition s).leftSet := by
  ext x; simp only [sideDirFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ((F.partition s).mem_left_iff x).symm

theorem sideDirFinset_true_eq_right (s : Fin 3) :
    F.sideDirFinset s true = (F.partition s).rightSet := by
  ext x; simp only [sideDirFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ((F.partition s).mem_right_iff x).symm

theorem sideDirFinset_paperPairCondition (s : Fin 3) (d : Bool) :
    PaperPairCondition (F.rank s) (F.sideDirFinset s d) := by
  cases d with
  | false => rw [F.sideDirFinset_false_eq_left s]; exact (F.partition s).paperPairCondition_left
  | true => rw [F.sideDirFinset_true_eq_right s]; exact (F.partition s).paperPairCondition_right

theorem order_agreement (i : Fin 6)
    (x₁ x₂ : { x : F.sideEvent (triangleInSide i) //
      (F.partition (triangleInSide i)).dirOf x = F.dIn i }) :
    F.rank (triangleInSide i) x₁.1 < F.rank (triangleInSide i) x₂.1 ↔
      F.rank (triangleOutSide i) (F.equiv i x₁).1 <
        F.rank (triangleOutSide i) (F.equiv i x₂).1 := by
  rw [F.key_strictMono, F.key_strictMono, F.key_equiv i x₁, F.key_equiv i x₂]

theorem paperPairCondition_all (i : Fin 6) :
    PaperPairCondition (F.rank (triangleInSide i))
      (F.sideDirFinset (triangleInSide i) (F.dIn i)) ∧
    PaperPairCondition (F.rank (triangleOutSide i))
      (F.sideDirFinset (triangleOutSide i) (F.dOut i)) :=
  ⟨F.sideDirFinset_paperPairCondition _ _, F.sideDirFinset_paperPairCondition _ _⟩

theorem card_in_eq_card_out (i : Fin 6) :
    (F.sideDirFinset (triangleInSide i) (F.dIn i)).card =
      (F.sideDirFinset (triangleOutSide i) (F.dOut i)).card := by
  have hL : (F.sideDirFinset (triangleInSide i) (F.dIn i)).card =
      Fintype.card { x : F.sideEvent (triangleInSide i) //
        (F.partition (triangleInSide i)).dirOf x = F.dIn i } := by
    rw [Fintype.card_subtype]; rfl
  have hR : (F.sideDirFinset (triangleOutSide i) (F.dOut i)).card =
      Fintype.card { y : F.sideEvent (triangleOutSide i) //
        (F.partition (triangleOutSide i)).dirOf y = F.dOut i } := by
    rw [Fintype.card_subtype]; rfl
  rw [hL, hR]; exact Fintype.card_congr (F.equiv i)

theorem total_in_card_eq_total_out_card :
    ∑ i : Fin 6, (F.sideDirFinset (triangleInSide i) (F.dIn i)).card =
      ∑ i : Fin 6, (F.sideDirFinset (triangleOutSide i) (F.dOut i)).card :=
  Finset.sum_congr rfl fun i _ => F.card_in_eq_card_out i

end FaceSixPairSpec

theorem paperPairCondition_of_isInitial_or_isFinal_univ
    {α : Type*} (rank : α → ℕ) (F : Finset α)
    (h : IsInitialSegment rank F ∨ IsFinalSegment rank F) :
    PaperPairCondition rank F := h

def adjacentSwitchCount {n : ℕ} (p : Fin n → Prop) [DecidablePred p] : ℕ :=
  (Finset.univ.filter fun k : Fin (n - 1) =>
    ¬ (p ⟨k.1, by omega⟩ ↔ p ⟨k.1 + 1, by omega⟩)).card

theorem switch_count_le_one_of_initial {n : ℕ} (rank : Fin n → ℕ)
    (hmono : StrictMono rank) (F : Finset (Fin n))
    (hinit : IsInitialSegment rank F) :
    adjacentSwitchCount (fun i => i ∈ F) ≤ 1 := by
  have hstep : ∀ k : Fin (n - 1),
      ¬ (⟨k.1, by omega⟩ ∈ F ↔ ⟨k.1 + 1, by omega⟩ ∈ F) →
      ⟨k.1, by omega⟩ ∈ F ∧ ⟨k.1 + 1, by omega⟩ ∉ F := by
    intro k hk
    by_cases h1 : (⟨k.1, by omega⟩ : Fin n) ∈ F
    · refine ⟨h1, fun h2 => hk ⟨fun _ => h2, fun _ => h1⟩⟩
    · exfalso
      by_cases h2 : (⟨k.1 + 1, by omega⟩ : Fin n) ∈ F
      · have hlt : rank ⟨k.1, by omega⟩ < rank ⟨k.1 + 1, by omega⟩ :=
          hmono (by show k.1 < k.1 + 1; omega)
        exact h1 (hinit h2 hlt)
      · exact hk ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
  unfold adjacentSwitchCount
  refine Finset.card_le_one.mpr ?_
  intro k₁ hk₁ k₂ hk₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
  have hs₁ := hstep k₁ hk₁; have hs₂ := hstep k₂ hk₂
  rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
  · have hle : k₁.1 + 1 ≤ k₂.1 := by omega
    rcases Nat.lt_or_eq_of_le hle with hlt' | heq'
    · exact False.elim (hs₁.2 (hinit hs₂.1 (hmono hlt')))
    · have hf : (⟨k₁.1 + 1, by omega⟩ : Fin n) = ⟨k₂.1, by omega⟩ := Fin.ext heq'
      exact False.elim (hs₁.2 (hf ▸ hs₂.1))
  · exact Fin.ext heq
  · have hle : k₂.1 + 1 ≤ k₁.1 := by omega
    rcases Nat.lt_or_eq_of_le hle with hlt' | heq'
    · exact False.elim (hs₂.2 (hinit hs₁.1 (hmono hlt')))
    · have hf : (⟨k₂.1 + 1, by omega⟩ : Fin n) = ⟨k₁.1, by omega⟩ := Fin.ext heq'
      exact False.elim (hs₂.2 (hf ▸ hs₁.1))

theorem switch_count_le_one_of_final {n : ℕ} (rank : Fin n → ℕ)
    (hmono : StrictMono rank) (F : Finset (Fin n))
    (hfinal : IsFinalSegment rank F) :
    adjacentSwitchCount (fun i => i ∈ F) ≤ 1 := by
  have hstep : ∀ k : Fin (n - 1),
      ¬ (⟨k.1, by omega⟩ ∈ F ↔ ⟨k.1 + 1, by omega⟩ ∈ F) →
      ⟨k.1, by omega⟩ ∉ F ∧ ⟨k.1 + 1, by omega⟩ ∈ F := by
    intro k hk
    by_cases h1 : (⟨k.1, by omega⟩ : Fin n) ∈ F
    · exfalso
      have hlt : rank ⟨k.1, by omega⟩ < rank ⟨k.1 + 1, by omega⟩ :=
        hmono (by show k.1 < k.1 + 1; omega)
      exact hk ⟨fun _ => hfinal h1 hlt, fun _ => h1⟩
    · refine ⟨h1, ?_⟩
      by_contra h2
      exact hk ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
  unfold adjacentSwitchCount
  refine Finset.card_le_one.mpr ?_
  intro k₁ hk₁ k₂ hk₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
  have hs₁ := hstep k₁ hk₁; have hs₂ := hstep k₂ hk₂
  rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
  · have hle : k₁.1 + 1 ≤ k₂.1 := by omega
    rcases Nat.lt_or_eq_of_le hle with hlt' | heq'
    · exact False.elim (hs₂.1 (hfinal hs₁.2 (hmono hlt')))
    · have hf : (⟨k₁.1 + 1, by omega⟩ : Fin n) = ⟨k₂.1, by omega⟩ := Fin.ext heq'
      exact False.elim (hs₂.1 (hf ▸ hs₁.2))
  · exact Fin.ext heq
  · have hle : k₂.1 + 1 ≤ k₁.1 := by omega
    rcases Nat.lt_or_eq_of_le hle with hlt' | heq'
    · exact False.elim (hs₁.1 (hfinal hs₂.2 (hmono hlt')))
    · have hf : (⟨k₂.1 + 1, by omega⟩ : Fin n) = ⟨k₁.1, by omega⟩ := Fin.ext heq'
      exact False.elim (hs₁.1 (hf ▸ hs₂.2))

theorem switch_count_le_one_of_paperPairCondition {n : ℕ} (rank : Fin n → ℕ)
    (hmono : StrictMono rank) (F : Finset (Fin n))
    (hpaper : PaperPairCondition rank F) :
    adjacentSwitchCount (fun i => i ∈ F) ≤ 1 := by
  rcases hpaper with hinit | hfinal
  · exact switch_count_le_one_of_initial rank hmono F hinit
  · exact switch_count_le_one_of_final rank hmono F hfinal

end PSS.Topology.ActualPassagePairBundle
