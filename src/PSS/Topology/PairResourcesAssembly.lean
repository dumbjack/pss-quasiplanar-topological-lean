module

public import PSS.Topology.TraceConstruction
public import PSS.Topology.OrientedSideSystemBridge

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PSS.Topology

def trianglePairIndex : Fin 6 → Fin 3 × Fin 2 × Fin 3 × Fin 2
  | 0 => (0, 0, 1, 1)
  | 1 => (0, 0, 2, 1)
  | 2 => (1, 0, 0, 1)
  | 3 => (1, 0, 2, 1)
  | 4 => (2, 0, 0, 1)
  | 5 => (2, 0, 1, 1)

abbrev triangleInSide (i : Fin 6) : Fin 3 := (trianglePairIndex i).1
abbrev triangleInDir (i : Fin 6) : Fin 2 := (trianglePairIndex i).2.1
abbrev triangleOutSide (i : Fin 6) : Fin 3 := (trianglePairIndex i).2.2.1
abbrev triangleOutDir (i : Fin 6) : Fin 2 := (trianglePairIndex i).2.2.2

theorem trianglePairIndex_dirIn (i : Fin 6) : triangleInDir i = 0 := by fin_cases i <;> rfl
theorem trianglePairIndex_dirOut (i : Fin 6) : triangleOutDir i = 1 := by fin_cases i <;> rfl
theorem trianglePairIndex_ne (i : Fin 6) : triangleInSide i ≠ triangleOutSide i := by fin_cases i <;> decide

theorem trianglePairIndex_injective : Function.Injective trianglePairIndex := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [trianglePairIndex]

def trianglePairIndexInv : { p : Fin 3 × Fin 3 // p.1 ≠ p.2 } → Fin 6
  | ⟨(0, 1), _⟩ => 0
  | ⟨(0, 2), _⟩ => 1
  | ⟨(1, 0), _⟩ => 2
  | ⟨(1, 2), _⟩ => 3
  | ⟨(2, 0), _⟩ => 4
  | ⟨(2, 1), _⟩ => 5
  | ⟨(0, 0), h⟩ => absurd rfl h
  | ⟨(1, 1), h⟩ => absurd rfl h
  | ⟨(2, 2), h⟩ => absurd rfl h

def trianglePairIndexEquiv : Fin 6 ≃ { p : Fin 3 × Fin 3 // p.1 ≠ p.2 } where
  toFun i := ⟨(triangleInSide i, triangleOutSide i), trianglePairIndex_ne i⟩
  invFun := trianglePairIndexInv
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨r, s⟩, h⟩
    fin_cases r <;> fin_cases s <;> first | exact absurd rfl h | rfl

theorem trianglePairIndex_exists_unique (r s : Fin 3) (h : r ≠ s) :
    ∃! i : Fin 6, triangleInSide i = r ∧ triangleOutSide i = s := by
  refine ⟨trianglePairIndexInv ⟨(r, s), h⟩, ?_, ?_⟩
  · have hval := congrArg Subtype.val (trianglePairIndexEquiv.apply_symm_apply ⟨(r, s), h⟩)
    exact ⟨congrArg Prod.fst hval, congrArg Prod.snd hval⟩
  · intro i hi
    apply trianglePairIndexEquiv.injective
    have hval := trianglePairIndexEquiv.apply_symm_apply ⟨(r, s), h⟩
    apply Subtype.ext
    change (triangleInSide i, triangleOutSide i) = (trianglePairIndexEquiv (trianglePairIndexInv ⟨(r, s), h⟩)).1
    have hsym : (trianglePairIndexEquiv (trianglePairIndexInv ⟨(r, s), h⟩)).1 = (r, s) :=
      congrArg Subtype.val hval
    rw [hsym]
    exact Prod.ext hi.1 hi.2

structure OrientedFacePairBundle {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    (D : Drawing G) (R Faces : Type*) (E : R → Type*) [∀ r, Fintype (E r)] where
  system : ∀ r, TwoOrderCrossingSystem D (E r)
  faceSide : Faces → Fin 3 → R
  pair : ∀ f i, SidePairData
    (system (faceSide f (triangleInSide i)))
    (system (faceSide f (triangleOutSide i)))
  pair_condition : ∀ f i, (pair f i).PaperPairCondition

def OrientedFacePairBundle.toPairResources {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    {D : Drawing G} {R Faces : Type*} {E : R → Type*} [∀ r, Fintype (E r)]
    (B : OrientedFacePairBundle D R Faces E) : PairResources D R Faces E where
  system := B.system
  sideA f i := B.faceSide f (triangleInSide i)
  sideB f i := B.faceSide f (triangleOutSide i)
  pair := B.pair
  pair_condition := B.pair_condition

theorem sideWitness_card_total_le {R : Type*} [Fintype R]
    (SideW : R → Type*) [∀ r, Fintype (SideW r)] (k : ℕ)
    (hbound : ∀ r : R, Fintype.card (SideW r) ≤ k - 1) :
    Fintype.card (Σ r : R, SideW r) ≤ (k - 1) * Fintype.card R := by
  rw [Fintype.card_sigma]
  calc
    ∑ r : R, Fintype.card (SideW r) ≤ ∑ _r : R, (k - 1) :=
      Finset.sum_le_sum fun r _ => hbound r
    _ = Fintype.card R * (k - 1) := by simp [Finset.sum_const]
    _ = (k - 1) * Fintype.card R := Nat.mul_comm _ _

theorem pairWitness_card_total_le {Faces : Type*} [Fintype Faces]
    (TriW : Faces → Fin 6 → Type*) [∀ f i, Fintype (TriW f i)] (k : ℕ)
    (hbound : ∀ (f : Faces) (i : Fin 6), Fintype.card (TriW f i) ≤ k ^ 2) :
    Fintype.card (Σ f : Faces, Σ i : Fin 6, TriW f i) ≤ 6 * k ^ 2 * Fintype.card Faces := by
  rw [Fintype.card_sigma]
  calc
    ∑ f : Faces, Fintype.card (Σ i : Fin 6, TriW f i)
        = ∑ f : Faces, ∑ i : Fin 6, Fintype.card (TriW f i) := by simp only [Fintype.card_sigma]
    _ ≤ ∑ _f : Faces, ∑ _i : Fin 6, k ^ 2 :=
          Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun i _ => hbound f i
    _ = ∑ _f : Faces, (6 * k ^ 2) := by
          congr 1; ext _f; simp [Finset.sum_const, Fintype.card_fin]
    _ = Fintype.card Faces * (6 * k ^ 2) := by simp [Finset.sum_const]
    _ = 6 * k ^ 2 * Fintype.card Faces := Nat.mul_comm _ _

theorem witness_card_total_le {R Faces : Type*} [Fintype R] [Fintype Faces]
    (SideW : R → Type*) [∀ r, Fintype (SideW r)]
    (TriW : Faces → Fin 6 → Type*) [∀ f i, Fintype (TriW f i)] (k : ℕ)
    (hSide : ∀ r : R, Fintype.card (SideW r) ≤ k - 1)
    (hTri : ∀ (f : Faces) (i : Fin 6), Fintype.card (TriW f i) ≤ k ^ 2) :
    Fintype.card ((Σ r : R, SideW r) ⊕ (Σ f : Faces, Σ i : Fin 6, TriW f i)) ≤
      (k - 1) * Fintype.card R + 6 * k ^ 2 * Fintype.card Faces := by
  rw [Fintype.card_sum]
  exact Nat.add_le_add (sideWitness_card_total_le SideW k hSide)
    (pairWitness_card_total_le TriW k hTri)

inductive ValidEventChain {α : Type*} (step : α → α → Prop) : List α → Prop
  | single (a : α) : ValidEventChain step [a]
  | cons {a b : α} {rest : List α} (h : step a b)
      (ht : ValidEventChain step (b :: rest)) :
      ValidEventChain step (a :: b :: rest)

theorem ValidEventChain.nonempty {α : Type*} {step : α → α → Prop} {l : List α}
    (h : ValidEventChain step l) : l ≠ [] := by cases h <;> simp

theorem ValidEventChain.append {α : Type*} {step : α → α → Prop} :
    ∀ {l₁ l₂ : List α} (h₁ : ValidEventChain step l₁) (h₂ : ValidEventChain step l₂),
      step (l₁.getLast h₁.nonempty) (l₂.head h₂.nonempty) →
      ValidEventChain step (l₁ ++ l₂)
  | [a], b :: rest, .single _, h₂, hjoin => by simpa using ValidEventChain.cons hjoin h₂
  | a :: b :: rest, l₂, .cons hab htail, h₂, hjoin => by
      have hlast : (a :: b :: rest).getLast (ValidEventChain.cons hab htail).nonempty =
          (b :: rest).getLast htail.nonempty := by simp [List.getLast_cons]
      rw [hlast] at hjoin
      exact ValidEventChain.cons hab (htail.append h₂ hjoin)

theorem ValidEventChain.exists_switch_of_ne {α β : Type*} {step : α → α → Prop} (label : α → β) :
    ∀ {l : List α} (h : ValidEventChain step l),
      label (l.head h.nonempty) ≠ label (l.getLast h.nonempty) →
      ∃ a b, step a b ∧ label a ≠ label b
  | [a], .single _, hne => absurd rfl hne
  | a :: b :: rest, .cons hab htail, hne => by
      by_cases hstep : label a = label b
      · have hne' : label ((b :: rest).head htail.nonempty) ≠
            label ((b :: rest).getLast htail.nonempty) := by
          simpa [List.getLast_cons, hstep] using hne
        exact exists_switch_of_ne label htail hne'
      · exact ⟨a, b, hab, hstep⟩

end PSS.Topology
