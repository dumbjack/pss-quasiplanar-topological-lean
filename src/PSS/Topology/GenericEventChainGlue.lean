module

public import PSS.Topology.ConcreteEventTraceAssembly
public import PSS.Topology.TraceConstruction

@[expose] public section

/-!
# Generic Event Chain Glue

Packages a concrete event-chain witness scheme for `Edge G` directly against a
`PSS.Topology.PairResources D R T E` instance, converts it into an
`EventChainWitnessSystem`, and derives the `60 * k^2 * n` and `180 * k^2 * n`
edge bounds.
-/

noncomputable section

namespace PSS.Topology

/-- Adapter packaging a concrete event-chain witness scheme for `Edge G`
directly against a `PairResources D R T E` instance. -/
structure PairResourcesChainAdapter
    {V : Type*} [LinearOrder V] {G : SimpleGraph V} {D : Drawing G}
    {R T : Type*} {E : R → Type*} [∀ r, Fintype (E r)]
    (P : PairResources D R T E) where
  step : (Σ r, E r) → (Σ r, E r) → Prop
  edge_events : Edge G → List (Σ r, E r)
  edge_chain_valid : ∀ a : Edge G, ConcreteValidChain step (edge_events a)
  nextEdge : (Σ r, E r) → Option (Edge G)
  boundary_label_ne :
    ∀ a : Edge G,
      nextEdge ((edge_events a).head (edge_chain_valid a).nonempty) ≠
        nextEdge ((edge_events a).getLast (edge_chain_valid a).nonempty)
  none_event_spec :
    ∀ (a : Edge G) (e : Σ r, E r),
      e ∈ edge_events a →
      nextEdge e = none →
      (P.system e.1).edge e.2 = a ∧
        ¬ ∃ y, (P.system e.1).IsSuccessorRecovery e.2 y
  switch_event_spec :
    ∀ (a : Edge G) (e₁ e₂ : Σ r, E r),
      e₁ ∈ edge_events a →
      e₂ ∈ edge_events a →
      step e₁ e₂ →
      nextEdge e₁ ≠ nextEdge e₂ →
      ∃ (t : T) (i : Fin 6) (x : {x // x ∈ (P.pair t i).F}),
        (P.pair t i).Switch x ∧ (P.system (P.sideA t i)).edge x.1 = a

namespace PairResourcesChainAdapter

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V} {D : Drawing G}
variable {R T : Type*} {E : R → Type*} [∀ r, Fintype (E r)]
variable {P : PairResources D R T E}

/-- Construct an `EventChainWitnessSystem` over `P.Witness` from a
`PairResourcesChainAdapter P`. -/
def toEventChainWitnessSystem (A : PairResourcesChainAdapter P) :
    EventChainWitnessSystem (Edge G) R T E P.Witness where
  step := A.step
  proj := P.project
  edge_events := A.edge_events
  edge_chain_valid := A.edge_chain_valid
  nextEdge := A.nextEdge
  boundary_label_ne := A.boundary_label_ne
  side_witness_of_none := by
    intro a e he hnone
    rcases A.none_event_spec a e he hnone with ⟨hedge, habsent⟩
    exact ⟨Sum.inl ⟨e.1, ⟨e.2, habsent⟩⟩, hedge⟩
  triangle_witness_of_switch := by
    intro a e₁ e₂ he₁ he₂ hstep hne
    rcases A.switch_event_spec a e₁ e₂ he₁ he₂ hstep hne with
      ⟨t, i, x, hsw, hedge⟩
    exact ⟨Sum.inr ⟨t, ⟨i, ⟨x, hsw⟩⟩⟩, hedge⟩

/-- Every edge `a : Edge G` admits a witness `w : P.Witness` projecting to `a`. -/
theorem exists_witness_for_edge (A : PairResourcesChainAdapter P) (a : Edge G) :
    ∃ w : P.Witness, P.project w = a :=
  A.toEventChainWitnessSystem.exists_witness a

/-- Injection/pigeonhole bound: at most one edge per witness. -/
theorem edge_card_le_witness_card (A : PairResourcesChainAdapter P)
    [Fintype (Edge G)] [Fintype R] [Fintype T] [Fintype P.Witness] :
    Fintype.card (Edge G) ≤ Fintype.card P.Witness :=
  A.toEventChainWitnessSystem.edge_card_le_witness_card

/-- Aggregate resource bound: if each side yields at most `k - 1` side witnesses
and each of the 6 triangle pairs yields at most `k ^ 2` pair witnesses, then
`|Edge G| ≤ (k - 1) * |R| + 6 * k ^ 2 * |T|`. -/
theorem edge_card_le_resource_sum (A : PairResourcesChainAdapter P)
    [Fintype (Edge G)] [Fintype R] [Fintype T]
    {k : ℕ}
    [∀ r, Fintype (P.SideWitness r)]
    [∀ t i, Fintype (P.PairWitness t i)]
    (hside : ∀ r : R, Fintype.card (P.SideWitness r) ≤ k - 1)
    (hpair : ∀ (t : T) (i : Fin 6), Fintype.card (P.PairWitness t i) ≤ k ^ 2) :
    Fintype.card (Edge G) ≤ (k - 1) * Fintype.card R + 6 * k ^ 2 * Fintype.card T :=
  le_trans A.edge_card_le_witness_card
    (witness_card_total_le P.SideWitness P.PairWitness k hside hpair)

/-- Tight intermediate bound: under `1 ≤ n`, `|R| ≤ 2 * (9 * n + 3)`, and
`|T| ≤ 5 * n + 1`, we have `|Edge G| ≤ 60 * k ^ 2 * n`. -/
theorem edge_card_le_60_k_sq_n (A : PairResourcesChainAdapter P)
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
  PSS.Topology.edge_card_le_60_k_sq_n hn
    (A.edge_card_le_resource_sum hside hpair) hR hT

/-- Global bound `|Edge G| ≤ 180 * k ^ 2 * n` obtained directly from the tighter
`60 * k ^ 2 * n` intermediate bound. -/
theorem edge_card_le_180_k_sq_n (A : PairResourcesChainAdapter P)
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
  PSS.Topology.edge_card_le_180_k_sq_n hn
    (A.edge_card_le_resource_sum hside hpair) hR hT

end PairResourcesChainAdapter

end PSS.Topology
