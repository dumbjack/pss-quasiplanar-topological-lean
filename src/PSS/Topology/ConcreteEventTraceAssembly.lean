module

public import PSS.Topology.TraceConstruction
public import PSS.Topology.PairResourcesAssembly

@[expose] public section

namespace PSS.Topology

structure LabelChain (α : Type*) (β : Type*) (m : ℕ) where
  ev : Fin (m + 1) → α
  label : α → Option β

theorem LabelChain.has_none_or_all_some {α β : Type*} {m : ℕ}
    (c : LabelChain α β m) :
    (∃ i : Fin (m + 1), c.label (c.ev i) = none) ∨
      (∀ i : Fin (m + 1), ∃ b : β, c.label (c.ev i) = some b) := by
  by_cases h : ∃ i : Fin (m + 1), c.label (c.ev i) = none
  · exact Or.inl h
  · right; intro i
    cases hi : c.label (c.ev i) with
    | none => exact False.elim (h ⟨i, hi⟩)
    | some b => exact ⟨b, rfl⟩

theorem LabelChain.exists_change_of_endpoints_ne {α β : Type*} {m : ℕ}
    (c : LabelChain α β m)
    (hne : c.label (c.ev 0) ≠ c.label (c.ev (Fin.last m))) :
    ∃ i : Fin m, c.label (c.ev i.castSucc) ≠ c.label (c.ev i.succ) := by
  induction m with
  | zero => exact False.elim (hne rfl)
  | succ k ih =>
    by_cases hstep :
        c.label (c.ev (0 : Fin (k + 1)).castSucc) =
          c.label (c.ev (0 : Fin (k + 1)).succ)
    · let c' : LabelChain α β k := { ev := fun j => c.ev j.succ, label := c.label }
      have hne' : c'.label (c'.ev 0) ≠ c'.label (c'.ev (Fin.last k)) := by
        change c.label (c.ev (0 : Fin (k + 1)).succ) ≠ c.label (c.ev (Fin.last k).succ)
        intro hEq'; apply hne
        have hlast : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
        calc c.label (c.ev 0) = c.label (c.ev (0 : Fin (k + 1)).succ) := hstep
          _ = c.label (c.ev (Fin.last k).succ) := hEq'
          _ = c.label (c.ev (Fin.last (k + 1))) := by rw [hlast]
      rcases ih c' hne' with ⟨j, hj⟩
      refine ⟨j.succ, ?_⟩
      change c.label (c.ev j.succ.castSucc) ≠ c.label (c.ev j.succ.succ)
      have hcast : j.succ.castSucc = j.castSucc.succ := by apply Fin.ext; simp
      rw [hcast]; exact hj
    · exact ⟨0, hstep⟩

theorem LabelChain.exists_change_of_boundary_ne {α β : Type*} {m : ℕ}
    (c : LabelChain α β m)
    (_hall : ∀ i : Fin (m + 1), ∃ b : β, c.label (c.ev i) = some b)
    (hne : c.label (c.ev 0) ≠ c.label (c.ev (Fin.last m))) :
    ∃ i : Fin m, c.label (c.ev i.castSucc) ≠ c.label (c.ev i.succ) :=
  c.exists_change_of_endpoints_ne hne

theorem LabelChain.exists_change_of_boundary_ne_some {α β : Type*} {m : ℕ}
    (c : LabelChain α β m) {b₀ b₁ : β}
    (h₀ : c.label (c.ev 0) = some b₀) (h₁ : c.label (c.ev (Fin.last m)) = some b₁)
    (hne : b₀ ≠ b₁) :
    ∃ i : Fin m, c.label (c.ev i.castSucc) ≠ c.label (c.ev i.succ) := by
  apply c.exists_change_of_endpoints_ne
  rw [h₀, h₁]; intro h; exact hne (Option.some.inj h)

noncomputable def LabelChain.changeIndices {α β : Type*} {m : ℕ}
    (c : LabelChain α β m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i : Fin m => c.label (c.ev i.castSucc) ≠ c.label (c.ev i.succ)

theorem LabelChain.changeIndices_nonempty_of_endpoints_ne {α β : Type*} {m : ℕ}
    (c : LabelChain α β m)
    (hne : c.label (c.ev 0) ≠ c.label (c.ev (Fin.last m))) :
    c.changeIndices.Nonempty := by
  classical
  rcases c.exists_change_of_endpoints_ne hne with ⟨i, hi⟩
  exact ⟨i, by simp [LabelChain.changeIndices, hi]⟩

theorem LabelChain.count_changes_pos_of_boundary_ne {α β : Type*} {m : ℕ}
    (c : LabelChain α β m)
    (_hall : ∀ i : Fin (m + 1), ∃ b : β, c.label (c.ev i) = some b)
    (hne : c.label (c.ev 0) ≠ c.label (c.ev (Fin.last m))) :
    c.changeIndices.Nonempty ∧ 1 ≤ c.changeIndices.card := by
  have hneSet := c.changeIndices_nonempty_of_endpoints_ne hne
  exact ⟨hneSet, Nat.succ_le_of_lt (Finset.card_pos.mpr hneSet)⟩

noncomputable def witnessChoice {E W : Type*} (proj : W → E)
    (hsurj : ∀ a : E, ∃ w : W, proj w = a) : E → W :=
  fun a => Classical.choose (hsurj a)

theorem witnessChoice_proj {E W : Type*} (proj : W → E)
    (hsurj : ∀ a : E, ∃ w : W, proj w = a) (a : E) :
    proj (witnessChoice proj hsurj a) = a :=
  Classical.choose_spec (hsurj a)

theorem pair_witness_injection {E W : Type*} (proj : W → E)
    (hsurj : ∀ a : E, ∃ w : W, proj w = a) :
    Function.Injective (witnessChoice proj hsurj) := by
  intro a₁ a₂ h
  rw [← witnessChoice_proj proj hsurj a₁, ← witnessChoice_proj proj hsurj a₂, h]

theorem pigeonhole_edge_bound {E W : Type*} [Fintype E] [Fintype W]
    (proj : W → E) (hsurj : ∀ a : E, ∃ w : W, proj w = a) :
    Fintype.card E ≤ Fintype.card W :=
  Fintype.card_le_of_injective (witnessChoice proj hsurj) (pair_witness_injection proj hsurj)

theorem pigeonhole_edge_bound_of_eq {E W : Type*} [Fintype E] [Fintype W]
    {edgeCount : ℕ} (hcount : edgeCount = Fintype.card E)
    (proj : W → E) (hsurj : ∀ a : E, ∃ w : W, proj w = a) :
    edgeCount ≤ Fintype.card W := by
  rw [hcount]; exact pigeonhole_edge_bound proj hsurj

inductive ConcreteValidChain {α : Type*} (step : α → α → Prop) : List α → Prop
  | single (a : α) : ConcreteValidChain step [a]
  | cons {a b : α} {rest : List α} (hstep : step a b)
      (htail : ConcreteValidChain step (b :: rest)) :
      ConcreteValidChain step (a :: b :: rest)

theorem ConcreteValidChain.nonempty {α : Type*} {step : α → α → Prop} {l : List α}
    (h : ConcreteValidChain step l) : l ≠ [] := by cases h <;> simp

theorem ConcreteValidChain.append {α : Type*} {step : α → α → Prop} {l₁ l₂ : List α}
    (h₁ : ConcreteValidChain step l₁) (h₂ : ConcreteValidChain step l₂)
    (hbridge : step (l₁.getLast h₁.nonempty) (l₂.head h₂.nonempty)) :
    ConcreteValidChain step (l₁ ++ l₂) := by
  induction h₁ with
  | single a =>
    cases h₂ with
    | single b => exact ConcreteValidChain.cons hbridge (ConcreteValidChain.single b)
    | cons hs ht => exact ConcreteValidChain.cons hbridge (ConcreteValidChain.cons hs ht)
  | cons hs _ ih => exact ConcreteValidChain.cons hs (ih hbridge)

theorem ConcreteValidChain.exists_switch_of_ne {α β : Type*} {step : α → α → Prop}
    (f : α → β) {l : List α} (h : ConcreteValidChain step l)
    (hne : f (l.head h.nonempty) ≠ f (l.getLast h.nonempty)) :
    ∃ a b, a ∈ l ∧ b ∈ l ∧ step a b ∧ f a ≠ f b := by
  induction h with
  | single _ => exact False.elim (hne rfl)
  | @cons a b rest hs _ ih =>
    by_cases hEq : f a = f b
    · rcases ih (fun htailEq => hne (hEq.trans htailEq)) with ⟨x, y, hx, hy, hxy, hne'⟩
      exact ⟨x, y, List.mem_cons_of_mem a hx, List.mem_cons_of_mem a hy, hxy, hne'⟩
    · exact ⟨a, b, by simp, by simp, hs, hEq⟩

theorem ConcreteValidChain.exists_none_or_some_switch_of_ne {α β : Type*}
    {step : α → α → Prop} (label : α → Option β) {l : List α}
    (h : ConcreteValidChain step l)
    (hne : label (l.head h.nonempty) ≠ label (l.getLast h.nonempty)) :
    (∃ e ∈ l, label e = none) ∨
      (∃ a b, a ∈ l ∧ b ∈ l ∧ step a b ∧
        ∃ x y : β, label a = some x ∧ label b = some y ∧ x ≠ y) := by
  rcases h.exists_switch_of_ne label hne with ⟨a, b, ha, hb, hstep, hab⟩
  cases hla : label a with
  | none => exact Or.inl ⟨a, ha, hla⟩
  | some x =>
    cases hlb : label b with
    | none => exact Or.inl ⟨b, hb, hlb⟩
    | some y => exact Or.inr ⟨a, b, ha, hb, hstep, x, y, hla, hlb, fun hxy => hab (by rw [hla, hlb, hxy])⟩

structure EventChainWitnessSystem
    (E : Type*) (R : Type*) (T : Type*) (Ev : R → Type*) (W : Type*) where
  step : (Σ r : R, Ev r) → (Σ r : R, Ev r) → Prop
  proj : W → E
  edge_events : E → List (Σ r : R, Ev r)
  edge_chain_valid : ∀ a : E, ConcreteValidChain step (edge_events a)
  nextEdge : (Σ r : R, Ev r) → Option E
  boundary_label_ne :
    ∀ a : E,
      nextEdge ((edge_events a).head (edge_chain_valid a).nonempty) ≠
        nextEdge ((edge_events a).getLast (edge_chain_valid a).nonempty)
  side_witness_of_none :
    ∀ (a : E) (e : Σ r : R, Ev r),
      e ∈ edge_events a → nextEdge e = none → ∃ w : W, proj w = a
  triangle_witness_of_switch :
    ∀ (a : E) (e₁ e₂ : Σ r : R, Ev r),
      e₁ ∈ edge_events a → e₂ ∈ edge_events a →
      step e₁ e₂ → nextEdge e₁ ≠ nextEdge e₂ → ∃ w : W, proj w = a

theorem EventChainWitnessSystem.exists_witness
    {E R T : Type*} {Ev : R → Type*} {W : Type*}
    (S : EventChainWitnessSystem E R T Ev W) (a : E) :
    ∃ w : W, S.proj w = a := by
  have hvalid := S.edge_chain_valid a
  rcases hvalid.exists_none_or_some_switch_of_ne S.nextEdge (S.boundary_label_ne a) with
    ⟨e, he, hnone⟩ | ⟨e₁, e₂, he₁, he₂, hstep, x, y, hx, hy, hxy⟩
  · exact S.side_witness_of_none a e he hnone
  · apply S.triangle_witness_of_switch a e₁ e₂ he₁ he₂ hstep
    rw [hx, hy]; intro hEq; exact hxy (Option.some.inj hEq)

noncomputable def EventChainWitnessSystem.edgeWitness
    {E R T : Type*} {Ev : R → Type*} {W : Type*}
    (S : EventChainWitnessSystem E R T Ev W) (a : E) :
    { w : W // S.proj w = a } :=
  ⟨Classical.choose (S.exists_witness a), Classical.choose_spec (S.exists_witness a)⟩

theorem EventChainWitnessSystem.edge_card_le_witness_card
    {E R T : Type*} {Ev : R → Type*} {W : Type*}
    [Fintype E] [Fintype W] (S : EventChainWitnessSystem E R T Ev W) :
    Fintype.card E ≤ Fintype.card W :=
  pigeonhole_edge_bound S.proj S.exists_witness

theorem edge_card_le_side_plus_pair
    {E WSide WPair : Type*} [Fintype E] [Fintype WSide] [Fintype WPair]
    {k cardR cardT : ℕ} (proj : WSide ⊕ WPair → E)
    (hsurj : ∀ a : E, ∃ w : WSide ⊕ WPair, proj w = a)
    (hside : Fintype.card WSide ≤ (k - 1) * cardR)
    (hpair : Fintype.card WPair ≤ 6 * k ^ 2 * cardT) :
    Fintype.card E ≤ (k - 1) * cardR + 6 * k ^ 2 * cardT := by
  have hpig := pigeonhole_edge_bound proj hsurj
  have hsum : Fintype.card (WSide ⊕ WPair) = Fintype.card WSide + Fintype.card WPair := Fintype.card_sum
  omega

theorem edge_card_le_60_k_sq_n
    {cardE cardR cardT k n : ℕ} (hn : 1 ≤ n)
    (he : cardE ≤ (k - 1) * cardR + 6 * k ^ 2 * cardT)
    (hr : cardR ≤ 2 * (9 * n + 3)) (ht : cardT ≤ 5 * n + 1) :
    cardE ≤ 60 * k ^ 2 * n := by
  have hk : k - 1 ≤ k ^ 2 := by
    cases k with
    | zero => simp
    | succ m =>
      have h1 : m ≤ m + 1 := Nat.le_succ m
      have h2 : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_self (m + 1)
      simpa [pow_two] using le_trans h1 h2
  have h1 : (k - 1) * cardR ≤ k ^ 2 * (24 * n) :=
    calc (k - 1) * cardR ≤ k ^ 2 * (2 * (9 * n + 3)) := Nat.mul_le_mul hk hr
      _ ≤ k ^ 2 * (24 * n) := Nat.mul_le_mul_left (k ^ 2) (by omega)
  have h2 : 6 * k ^ 2 * cardT ≤ 6 * k ^ 2 * (6 * n) :=
    Nat.mul_le_mul_left (6 * k ^ 2) (by omega)
  calc cardE ≤ (k - 1) * cardR + 6 * k ^ 2 * cardT := he
    _ ≤ k ^ 2 * (24 * n) + 6 * k ^ 2 * (6 * n) := Nat.add_le_add h1 h2
    _ = 60 * k ^ 2 * n := by ring

theorem edge_card_le_180_k_sq_n
    {cardE cardR cardT k n : ℕ} (hn : 1 ≤ n)
    (he : cardE ≤ (k - 1) * cardR + 6 * k ^ 2 * cardT)
    (hr : cardR ≤ 2 * (9 * n + 3)) (ht : cardT ≤ 5 * n + 1) :
    cardE ≤ 180 * k ^ 2 * n := by
  calc cardE ≤ 60 * k ^ 2 * n := edge_card_le_60_k_sq_n hn he hr ht
    _ ≤ 180 * k ^ 2 * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_right (k ^ 2) (by decide))

theorem EventChainWitnessSystem.edge_card_le_180_k_sq_n
    {E R T : Type*} {Ev : R → Type*} {WSide WPair : Type*}
    [Fintype E] [Fintype R] [Fintype T] [Fintype WSide] [Fintype WPair]
    (S : EventChainWitnessSystem E R T Ev (WSide ⊕ WPair))
    {k n : ℕ} (hn : 1 ≤ n)
    (hside : Fintype.card WSide ≤ (k - 1) * Fintype.card R)
    (hpair : Fintype.card WPair ≤ 6 * k ^ 2 * Fintype.card T)
    (hr : Fintype.card R ≤ 2 * (9 * n + 3)) (ht : Fintype.card T ≤ 5 * n + 1) :
    Fintype.card E ≤ 180 * k ^ 2 * n :=
  PSS.Topology.edge_card_le_180_k_sq_n hn
    (edge_card_le_side_plus_pair S.proj S.exists_witness hside hpair) hr ht

end PSS.Topology
