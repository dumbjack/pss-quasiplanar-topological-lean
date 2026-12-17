module

public import PSS.Topology.GenericEventChainGlue
public import PSS.Topology.ConcreteEventTraceAssembly

@[expose] public section

noncomputable section

namespace PSS.Topology

universe u v w

/-!
# Concrete Chain Construction

Bridges finite `Fin (m + 1)`-indexed event sequences (`List.ofFn`) and
`ConcreteValidChain` / `LabelChain` APIs, and packages per-edge concrete
chains into a `ConcreteChainSpec` yielding `PairResourcesChainAdapter P`
together with the `60 * k^2 * n` and `180 * k^2 * n` edge-cardinality bounds.
-/

/-! ## 1. `ConcreteValidChain.ofFin` and basic properties -/

/-- Construct the event list of a `Fin (m + 1)`-indexed sequence whose
consecutive entries satisfy `step`. -/
def ConcreteValidChain.ofFin {α : Type u} (step : α → α → Prop)
    (m : ℕ) (ev : Fin (m + 1) → α)
    (_hstep : ∀ i : Fin m, step (ev i.castSucc) (ev i.succ)) : List α :=
  List.ofFn ev

/-- Every `Fin (m + 1)`-indexed sequence satisfying `step` on consecutive
indices yields a `ConcreteValidChain`. -/
theorem ConcreteValidChain.ofFin_valid {α : Type u} {step : α → α → Prop}
    (m : ℕ) (ev : Fin (m + 1) → α)
    (hstep : ∀ i : Fin m, step (ev i.castSucc) (ev i.succ)) :
    ConcreteValidChain step (List.ofFn ev) := by
  induction m with
  | zero =>
    rw [List.ofFn_succ]
    simpa using ConcreteValidChain.single (ev 0)
  | succ m ih =>
    have htail : ∀ i : Fin m, step (ev i.castSucc.succ) (ev i.succ.succ) := by
      intro i
      simpa [Fin.castSucc_succ] using hstep i.succ
    have hih : ConcreteValidChain step (List.ofFn (fun i : Fin (m + 1) => ev i.succ)) :=
      ih (fun i => ev i.succ) htail
    rw [List.ofFn_succ (f := ev)]
    rw [List.ofFn_succ (f := fun i : Fin (m + 1) => ev i.succ)] at hih ⊢
    exact ConcreteValidChain.cons (by simpa using hstep 0) hih

/-- The head of `List.ofFn ev` (for `ev : Fin (m + 1) → α`) is `ev 0`. -/
theorem ConcreteValidChain.ofFin_head {α : Type u}
    (m : ℕ) (ev : Fin (m + 1) → α) :
    (List.ofFn ev).head (by simp) = ev 0 := by
  simp [List.ofFn_succ]

/-- The last element of `List.ofFn ev` (for `ev : Fin (m + 1) → α`) is `ev (Fin.last m)`. -/
theorem ConcreteValidChain.ofFin_getLast {α : Type u}
    (m : ℕ) (ev : Fin (m + 1) → α) :
    (List.ofFn ev).getLast (by simp) = ev (Fin.last m) := by
  induction m with
  | zero =>
    simp [List.ofFn_succ]
  | succ m ih =>
    simp only [List.ofFn_succ, List.getLast_cons (by simp : List.ofFn (fun i : Fin (m + 1) => ev i.succ) ≠ [])]
    simpa [Fin.succ_last] using ih (fun i => ev i.succ)

/-- Membership characterization for `List.ofFn ev`. -/
theorem ConcreteValidChain.mem_ofFin_iff {α : Type u}
    (m : ℕ) (ev : Fin (m + 1) → α) (x : α) :
    x ∈ List.ofFn ev ↔ ∃ i : Fin (m + 1), ev i = x :=
  List.mem_ofFn

/-! ## 2. `snoc`, `map`, and length-2 extraction -/

/-- Append a single element `b` to a valid chain when `step` links its last
element to `b`. -/
theorem ConcreteValidChain.snoc {α : Type u} {step : α → α → Prop}
    {l : List α} (h : ConcreteValidChain step l) {b : α}
    (hstep : step (l.getLast h.nonempty) b) :
    ConcreteValidChain step (l ++ [b]) :=
  h.append (ConcreteValidChain.single b) (by simpa using hstep)

/-- Push a `ConcreteValidChain` forward along a step-preserving map. -/
theorem ConcreteValidChain.map {α : Type u} {γ : Type v}
    {step₁ : α → α → Prop} {step₂ : γ → γ → Prop}
    (f : α → γ) (hf : ∀ x y, step₁ x y → step₂ (f x) (f y))
    {l : List α} (h : ConcreteValidChain step₁ l) :
    ConcreteValidChain step₂ (l.map f) := by
  induction h with
  | single a =>
    exact ConcreteValidChain.single (f a)
  | cons hab _ ih =>
    exact ConcreteValidChain.cons (hf _ _ hab) ih

/-- For a two-element chain `[a, b]` with `step a b` and `f a ≠ f b`, directly
extract the witnessing adjacent pair `(a, b)`. -/
theorem ConcreteValidChain.head_ne_getLast_of_length_eq_two {α : Type u} {γ : Type v}
    {step : α → α → Prop} {a b : α} (f : α → γ)
    (hab : step a b) (hne : f a ≠ f b) :
    ∃ x y : α, x ∈ ([a, b] : List α) ∧ y ∈ ([a, b] : List α) ∧
      step x y ∧ f x ≠ f y ∧ x = a ∧ y = b :=
  ⟨a, b, by simp, by simp, hab, hne, rfl, rfl⟩

/-! ## 3. Bridge between `LabelChain` and `ConcreteValidChain` -/

/-- Any `LabelChain α β m` whose events respect `step` and whose endpoints have
distinct labels contains either a `none`-labeled event in `Set.range c.ev` or an
adjacent `step`-related pair in `Set.range c.ev` with distinct `some` labels. -/
theorem ConcreteValidChain.exists_adjacent_switch_or_none_of_ofFin
    {α : Type u} {β : Type v} {step : α → α → Prop} {m : ℕ}
    (c : LabelChain α β m)
    (hstep : ∀ i : Fin m, step (c.ev i.castSucc) (c.ev i.succ))
    (hne : c.label (c.ev 0) ≠ c.label (c.ev (Fin.last m))) :
    (∃ i : Fin (m + 1), c.label (c.ev i) = none) ∨
    (∃ x y : α, x ∈ Set.range c.ev ∧ y ∈ Set.range c.ev ∧
      step x y ∧ ∃ lx ly : β, c.label x = some lx ∧ c.label y = some ly ∧ lx ≠ ly) := by
  have hv : ConcreteValidChain step (List.ofFn c.ev) :=
    ConcreteValidChain.ofFin_valid m c.ev hstep
  have hne' :
      c.label ((List.ofFn c.ev).head hv.nonempty) ≠
      c.label ((List.ofFn c.ev).getLast hv.nonempty) := by
    rwa [ConcreteValidChain.ofFin_head m c.ev,
         ConcreteValidChain.ofFin_getLast m c.ev]
  rcases hv.exists_none_or_some_switch_of_ne c.label hne' with
    ⟨x, hx, hnone⟩ | ⟨x, y, hx, hy, hxy, lx, ly, hlx, hly, hdiff⟩
  · left
    rcases (ConcreteValidChain.mem_ofFin_iff m c.ev x).mp hx with ⟨i, rfl⟩
    exact ⟨i, hnone⟩
  · right
    rcases (ConcreteValidChain.mem_ofFin_iff m c.ev x).mp hx with ⟨i, hi⟩
    rcases (ConcreteValidChain.mem_ofFin_iff m c.ev y).mp hy with ⟨j, hj⟩
    exact ⟨x, y, ⟨i, hi⟩, ⟨j, hj⟩, hxy, lx, ly, hlx, hly, hdiff⟩

/-- Convert any `ConcreteValidChain step l` equipped with a labeling
`label : α → Option β` into a `LabelChain α β m` with `l.length = m + 1`,
matching endpoints, and consecutive `step` transitions. -/
theorem ConcreteValidChain.toLabelChain
    {α : Type u} {β : Type v} {step : α → α → Prop}
    {l : List α} (hv : ConcreteValidChain step l) (label : α → Option β) :
    ∃ (m : ℕ) (c : LabelChain α β m),
      l.length = m + 1 ∧
      c.label = label ∧
      c.ev 0 = l.head hv.nonempty ∧
      c.ev (Fin.last m) = l.getLast hv.nonempty ∧
      (∀ i : Fin m, step (c.ev i.castSucc) (c.ev i.succ)) := by
  induction hv with
  | single a =>
    refine ⟨0, { ev := fun _ => a, label := label }, by simp, rfl, rfl, rfl, ?_⟩
    intro i
    exact Fin.elim0 i
  | @cons a b rest hab hrest ih =>
    rcases ih with ⟨m, c, hlen, _, hhead, hlast, hstep⟩
    let ev' : Fin (m + 2) → α := Fin.cons a c.ev
    refine ⟨m + 1, { ev := ev', label := label }, by simp [hlen], rfl, ?_, ?_, ?_⟩
    · simp [ev']
    · simp [ev', Fin.cons_last, hlast, List.getLast_cons hrest.nonempty]
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa [ev', hhead] using hab
      · intro j
        simpa [ev', Fin.castSucc_succ] using hstep j

/-! ## 4. `ConcreteChainSpec` and `PairResourcesChainAdapter` -/

/-- Specification of per-edge `Fin (m + 1)`-indexed concrete event chains over
`Σ r, E r` respecting a transition relation `step`, packaged for conversion into
a `PairResourcesChainAdapter`. -/
structure ConcreteChainSpec
    {V : Type*} [LinearOrder V] {G : SimpleGraph V} {D : Drawing G}
    {R T : Type*} {E : R → Type*} [∀ r, Fintype (E r)]
    (P : PairResources D R T E) where
  step : (Σ r, E r) → (Σ r, E r) → Prop
  len : Edge G → ℕ
  ev : ∀ a : Edge G, Fin (len a + 1) → Σ r, E r
  step_valid : ∀ (a : Edge G) (i : Fin (len a)),
    step (ev a i.castSucc) (ev a i.succ)
  nextEdge : (Σ r, E r) → Option (Edge G)
  boundary_label_ne :
    ∀ a : Edge G,
      nextEdge (ev a 0) ≠ nextEdge (ev a (Fin.last (len a)))
  none_event_spec :
    ∀ (a : Edge G) (e : Σ r, E r),
      e ∈ List.ofFn (ev a) →
      nextEdge e = none →
      (P.system e.1).edge e.2 = a ∧
        ¬ ∃ y, (P.system e.1).IsSuccessorRecovery e.2 y
  switch_event_spec :
    ∀ (a : Edge G) (e₁ e₂ : Σ r, E r),
      e₁ ∈ List.ofFn (ev a) →
      e₂ ∈ List.ofFn (ev a) →
      step e₁ e₂ →
      nextEdge e₁ ≠ nextEdge e₂ →
      ∃ (t : T) (i : Fin 6) (x : {x // x ∈ (P.pair t i).F}),
        (P.pair t i).Switch x ∧ (P.system (P.sideA t i)).edge x.1 = a

namespace ConcreteChainSpec

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V} {D : Drawing G}
variable {R T : Type*} {E : R → Type*} [∀ r, Fintype (E r)]
variable {P : PairResources D R T E}

/-- Every edge in a `ConcreteChainSpec` realizes a `ConcreteValidChain`. -/
theorem chain_valid (S : ConcreteChainSpec P) (a : Edge G) :
    ConcreteValidChain S.step (List.ofFn (S.ev a)) :=
  ConcreteValidChain.ofFin_valid (S.len a) (S.ev a) (S.step_valid a)

/-- The head of the concrete chain for edge `a` is `S.ev a 0`. -/
theorem chain_head (S : ConcreteChainSpec P) (a : Edge G) :
    (List.ofFn (S.ev a)).head (by simp) = S.ev a 0 :=
  ConcreteValidChain.ofFin_head (S.len a) (S.ev a)

/-- The last event of the concrete chain for edge `a` is `S.ev a (Fin.last (S.len a))`. -/
theorem chain_getLast (S : ConcreteChainSpec P) (a : Edge G) :
    (List.ofFn (S.ev a)).getLast (by simp) = S.ev a (Fin.last (S.len a)) :=
  ConcreteValidChain.ofFin_getLast (S.len a) (S.ev a)

/-- Assemble a `PairResourcesChainAdapter P` from a `ConcreteChainSpec P`. -/
def toPairResourcesChainAdapter (S : ConcreteChainSpec P) :
    PairResourcesChainAdapter P where
  step := S.step
  edge_events := fun a => List.ofFn (S.ev a)
  edge_chain_valid := S.chain_valid
  nextEdge := S.nextEdge
  boundary_label_ne := by
    intro a
    rw [S.chain_head a, S.chain_getLast a]
    exact S.boundary_label_ne a
  none_event_spec := S.none_event_spec
  switch_event_spec := S.switch_event_spec

/-- Edge-cardinality upper bound `60 * k^2 * n` obtained from a
`ConcreteChainSpec` via its `PairResourcesChainAdapter`. -/
theorem edge_card_le_60_k_sq_n (S : ConcreteChainSpec P)
    [Fintype (Edge G)] [Fintype R] [Fintype T]
    {k n : ℕ}
    [∀ r, Fintype (P.SideWitness r)]
    [∀ t i, Fintype (P.PairWitness t i)]
    (hn : 1 ≤ n)
    (hR : Fintype.card R ≤ 2 * (9 * n + 3))
    (hT : Fintype.card T ≤ 5 * n + 1)
    (hside : ∀ r : R, Fintype.card (P.SideWitness r) ≤ k - 1)
    (hpair : ∀ (t : T) (i : Fin 6), Fintype.card (P.PairWitness t i) ≤ k ^ 2) :
    Fintype.card (Edge G) ≤ 60 * k ^ 2 * n :=
  S.toPairResourcesChainAdapter.edge_card_le_60_k_sq_n hn hR hT hside hpair

/-- Edge-cardinality upper bound `180 * k^2 * n` obtained from a
`ConcreteChainSpec` via its `PairResourcesChainAdapter`. -/
theorem edge_card_le_180_k_sq_n (S : ConcreteChainSpec P)
    [Fintype (Edge G)] [Fintype R] [Fintype T]
    {k n : ℕ}
    [∀ r, Fintype (P.SideWitness r)]
    [∀ t i, Fintype (P.PairWitness t i)]
    (hn : 1 ≤ n)
    (hR : Fintype.card R ≤ 2 * (9 * n + 3))
    (hT : Fintype.card T ≤ 5 * n + 1)
    (hside : ∀ r : R, Fintype.card (P.SideWitness r) ≤ k - 1)
    (hpair : ∀ (t : T) (i : Fin 6), Fintype.card (P.PairWitness t i) ≤ k ^ 2) :
    Fintype.card (Edge G) ≤ 180 * k ^ 2 * n :=
  S.toPairResourcesChainAdapter.edge_card_le_180_k_sq_n hn hR hT hside hpair

end ConcreteChainSpec

end PSS.Topology
