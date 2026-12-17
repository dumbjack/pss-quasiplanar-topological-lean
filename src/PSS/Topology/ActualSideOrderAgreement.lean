module

public import PSS.Topology.TrajectoryPairOrder
public import PSS.Topology.OrientedSideSystemBridge

@[expose] public section

noncomputable section
namespace PSS.Topology.ActualSideOrderAgreement
open scoped Classical

def IsInitialSegment {α : Type*} (rank : α → ℕ) (F : Finset α) : Prop :=
  ∀ ⦃x y : α⦄, x ∈ F → rank y < rank x → y ∈ F

def IsFinalSegment {α : Type*} (rank : α → ℕ) (F : Finset α) : Prop :=
  ∀ ⦃x y : α⦄, x ∈ F → rank x < rank y → y ∈ F

def PaperPairCondition {α : Type*} (rank : α → ℕ) (F : Finset α) : Prop :=
  IsInitialSegment rank F ∨ IsFinalSegment rank F

def IsOrderConvex {α : Type*} (rank : α → ℕ) (F : Finset α) : Prop :=
  ∀ ⦃x y z : α⦄, x ∈ F → z ∈ F → rank x < rank y → rank y < rank z → y ∈ F

theorem isOrderConvex_of_isInitialSegment {α : Type*} {rank : α → ℕ} {F : Finset α}
    (h : IsInitialSegment rank F) : IsOrderConvex rank F := by
  intro x y z _ hz _ hyz; exact h hz hyz

theorem isOrderConvex_of_isFinalSegment {α : Type*} {rank : α → ℕ} {F : Finset α}
    (h : IsFinalSegment rank F) : IsOrderConvex rank F := by
  intro x y z hx _ hxy _; exact h hx hxy

theorem isOrderConvex_of_paperPairCondition {α : Type*} {rank : α → ℕ} {F : Finset α}
    (h : PaperPairCondition rank F) : IsOrderConvex rank F :=
  h.elim isOrderConvex_of_isInitialSegment isOrderConvex_of_isFinalSegment

def dirSubset {α P : Type*} [Fintype α]
    (path : α → P) (takesDir : Bool → P → Prop) (d : Bool) : Finset α :=
  Finset.univ.filter (fun x => takesDir d (path x))

@[simp]
theorem mem_dirSubset {α P : Type*} [Fintype α]
    (path : α → P) (takesDir : Bool → P → Prop) (d : Bool) (x : α) :
    x ∈ dirSubset path takesDir d ↔ takesDir d (path x) := by
  simp only [dirSubset, Finset.mem_filter, Finset.mem_univ, true_and]

theorem dirSubset_false_isInitialSegment
    {α P K : Type*} [Fintype α] [LinearOrder K]
    (path : α → P) (takesDir : Bool → P → Prop) (key : P → K) (rank : α → ℕ)
    (hrank : ∀ a b : α, rank a < rank b ↔ key (path a) < key (path b))
    (hinit : ∀ ⦃p q : P⦄, takesDir false p → key q < key p → takesDir false q) :
    IsInitialSegment rank (dirSubset path takesDir false) := by
  intro x y hx hyx
  rw [mem_dirSubset] at hx ⊢
  exact hinit hx ((hrank y x).mp hyx)

theorem dirSubset_true_isFinalSegment
    {α P K : Type*} [Fintype α] [LinearOrder K]
    (path : α → P) (takesDir : Bool → P → Prop) (key : P → K) (rank : α → ℕ)
    (hrank : ∀ a b : α, rank a < rank b ↔ key (path a) < key (path b))
    (hfin : ∀ ⦃p q : P⦄, takesDir true p → key p < key q → takesDir true q) :
    IsFinalSegment rank (dirSubset path takesDir true) := by
  intro x y hx hxy
  rw [mem_dirSubset] at hx ⊢
  exact hfin hx ((hrank x y).mp hxy)

theorem dirSubset_paperPairCondition
    {α P K : Type*} [Fintype α] [LinearOrder K]
    (path : α → P) (takesDir : Bool → P → Prop) (key : P → K) (rank : α → ℕ)
    (hrank : ∀ a b : α, rank a < rank b ↔ key (path a) < key (path b))
    (hinit : ∀ ⦃p q : P⦄, takesDir false p → key q < key p → takesDir false q)
    (hfin : ∀ ⦃p q : P⦄, takesDir true p → key p < key q → takesDir true q)
    (d : Bool) :
    PaperPairCondition rank (dirSubset path takesDir d) := by
  cases d
  · exact Or.inl (dirSubset_false_isInitialSegment path takesDir key rank hrank hinit)
  · exact Or.inr (dirSubset_true_isFinalSegment path takesDir key rank hrank hfin)

theorem dirSubset_disjoint
    {α P : Type*} [Fintype α]
    (path : α → P) (takesDir : Bool → P → Prop)
    (hexcl : ∀ p : P, takesDir false p → ¬ takesDir true p) :
    Disjoint (dirSubset path takesDir false) (dirSubset path takesDir true) := by
  rw [Finset.disjoint_left]
  intro x hxF hxT
  rw [mem_dirSubset] at hxF hxT
  exact hexcl (path x) hxF hxT

theorem dirSubset_union_eq_univ
    {α P : Type*} [Fintype α]
    (path : α → P) (takesDir : Bool → P → Prop)
    (htot : ∀ p : P, takesDir false p ∨ takesDir true p) :
    dirSubset path takesDir false ∪ dirSubset path takesDir true = Finset.univ := by
  ext x
  simp only [Finset.mem_union, mem_dirSubset, Finset.mem_univ, iff_true]
  exact htot (path x)

theorem rankOfKey_lt_iff_of_takesDir_equiv
    {α β P Q K : Type*} [LinearOrder K]
    {F : Finset α} {H : Finset β}
    {dL dR : Bool}
    (path₁ : α → P) (path₂ : β → Q)
    (takesDir₁ : Bool → P → Prop) (takesDir₂ : Bool → Q → Prop)
    (key₁ : P → K) (key₂ : Q → K)
    (tailKey₁ : P → K) (tailKey₂ : Q → K)
    (rank₁ : α → ℕ) (rank₂ : β → ℕ)
    (hrank₁ : ∀ a b : α, rank₁ a < rank₁ b ↔ key₁ (path₁ a) < key₁ (path₁ b))
    (hrank₂ : ∀ a b : β, rank₂ a < rank₂ b ↔ key₂ (path₂ a) < key₂ (path₂ b))
    (htail₁ : ∀ {d : Bool} {p q : P}, takesDir₁ d p → takesDir₁ d q →
      (key₁ p < key₁ q ↔ tailKey₁ p < tailKey₁ q))
    (htail₂ : ∀ {d : Bool} {p q : Q}, takesDir₂ d p → takesDir₂ d q →
      (key₂ p < key₂ q ↔ tailKey₂ p < tailKey₂ q))
    (e : {x // x ∈ F} ≃ {y // y ∈ H})
    (hF : ∀ x ∈ F, takesDir₁ dL (path₁ x))
    (hH : ∀ y ∈ H, takesDir₂ dR (path₂ y))
    (htail_eq : ∀ x : {x // x ∈ F}, tailKey₂ (path₂ (e x).1) = tailKey₁ (path₁ x.1))
    (x y : {x // x ∈ F}) :
    rank₁ x.1 < rank₁ y.1 ↔ rank₂ (e x).1 < rank₂ (e y).1 := by
  calc
    rank₁ x.1 < rank₁ y.1 ↔ key₁ (path₁ x.1) < key₁ (path₁ y.1) := hrank₁ x.1 y.1
    _ ↔ tailKey₁ (path₁ x.1) < tailKey₁ (path₁ y.1) := htail₁ (hF x.1 x.2) (hF y.1 y.2)
    _ ↔ tailKey₂ (path₂ (e x).1) < tailKey₂ (path₂ (e y).1) := by rw [htail_eq x, htail_eq y]
    _ ↔ key₂ (path₂ (e x).1) < key₂ (path₂ (e y).1) := (htail₂ (hH (e x).1 (e x).2) (hH (e y).1 (e y).2)).symm
    _ ↔ rank₂ (e x).1 < rank₂ (e y).1 := (hrank₂ (e x).1 (e y).1).symm

structure SideEntrySystem (α P K : Type*) [Fintype α] [LinearOrder K] where
  path : α → P
  takesDir : Bool → P → Prop
  key : P → K
  entryRank : α → ℕ
  rank_lt_iff : ∀ a b : α, entryRank a < entryRank b ↔ key (path a) < key (path b)
  takesDir_false_initial : ∀ ⦃p q : P⦄, takesDir false p → key q < key p → takesDir false q
  takesDir_true_final : ∀ ⦃p q : P⦄, takesDir true p → key p < key q → takesDir true q

theorem sidePair_initial_or_final_closure
    {α P K : Type*} [Fintype α] [LinearOrder K]
    (S : SideEntrySystem α P K) (d : Bool) (F : Finset α)
    (hF : F = dirSubset S.path S.takesDir d) :
    PaperPairCondition S.entryRank F := by
  subst hF
  exact dirSubset_paperPairCondition S.path S.takesDir S.key S.entryRank
    S.rank_lt_iff S.takesDir_false_initial S.takesDir_true_final d

theorem triangle_six_pairs_paperPairCondition
    {α : Fin 3 → Type*} {P K : Type*} [∀ i, Fintype (α i)] [LinearOrder K]
    (S : ∀ i : Fin 3, SideEntrySystem (α i) P K)
    (exitDir : Fin 3 → Fin 3 → Bool)
    (pairF : ∀ i : Fin 3, Fin 3 → Finset (α i))
    (hpair : ∀ i j : Fin 3, i ≠ j →
      pairF i j = dirSubset (S i).path (S i).takesDir (exitDir i j)) :
    ∀ i j : Fin 3, i ≠ j → PaperPairCondition (S i).entryRank (pairF i j) := by
  intro i j hij
  exact sidePair_initial_or_final_closure (S i) (exitDir i j) (pairF i j) (hpair i j hij)

def IsImmediateSucc {α : Type*} (rank : α → ℕ) (x s : α) : Prop :=
  rank x < rank s ∧ ∀ z : α, rank x < rank z → rank s ≤ rank z

def IsImmediatePred {α : Type*} (rank : α → ℕ) (x p : α) : Prop :=
  rank p < rank x ∧ ∀ z : α, rank z < rank x → rank z ≤ rank p

theorem successor_leaves_initialSegment_implies_max
    {α : Type*} {rank : α → ℕ} {F : Finset α}
    (hinj : Function.Injective rank)
    (hinit : IsInitialSegment rank F)
    {x s : α} (hx : x ∈ F) (hs : IsImmediateSucc rank x s) (hs_out : s ∉ F) :
    ∀ w ∈ F, rank w ≤ rank x := by
  intro w hw
  by_contra hnot
  have hxw : rank x < rank w := Nat.lt_of_not_ge hnot
  have hsw : rank s ≤ rank w := hs.2 w hxw
  rcases Nat.lt_or_eq_of_le hsw with hlt | heq
  · exact hs_out (hinit hw hlt)
  · exact hs_out ((hinj heq) ▸ hw)

theorem predecessor_enters_finalSegment_implies_min
    {α : Type*} {rank : α → ℕ} {F : Finset α}
    (hinj : Function.Injective rank)
    (hfin : IsFinalSegment rank F)
    {x p : α} (hx : x ∈ F) (hp : IsImmediatePred rank x p) (hp_out : p ∉ F) :
    ∀ w ∈ F, rank x ≤ rank w := by
  intro w hw
  by_contra hnot
  have hwx : rank w < rank x := Nat.lt_of_not_ge hnot
  have hwp : rank w ≤ rank p := hp.2 w hwx
  rcases Nat.lt_or_eq_of_le hwp with hlt | heq
  · exact hp_out (hfin hw hlt)
  · exact hp_out ((hinj heq) ▸ hw)

end PSS.Topology.ActualSideOrderAgreement
