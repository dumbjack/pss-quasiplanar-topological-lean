module

public import PSS.Topology.GenericNetworkPerturbation

@[expose] public section
noncomputable section
namespace PSS.Topology

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} (C : ∀ e, (D.curve e).SimpleChain)

abbrev ChainNode := V ⊕ (Σ e : Edge G, Fin ((C e).n+1))

def chainNode (e : Edge G) (i : ℕ) : ChainNode C :=
  if i = 0 then Sum.inl e.source else
  if i = (C e).n then Sum.inl e.target else
  if h : i < (C e).n+1 then Sum.inr ⟨e,⟨i,h⟩⟩ else Sum.inl e.source

def chainNodePoint : ChainNode C → Point
  | .inl v => D.vertexPoint v
  | .inr ⟨e,i⟩ => (C e).f i.val

theorem chainNode_zero (e : Edge G) : chainNode C e 0 = Sum.inl e.source := by
  simp [chainNode]

theorem chainNode_last (e : Edge G) : chainNode C e (C e).n = Sum.inl e.target := by
  simp [chainNode,(C e).n_pos.ne']

theorem chainNode_inner (e : Edge G) (i : ℕ) (h0 : 0 < i) (hn : i < (C e).n) :
    chainNode C e i = Sum.inr ⟨e,⟨i,by omega⟩⟩ := by
  simp [chainNode,h0.ne',hn.ne,show i < (C e).n+1 by omega]

theorem chainNodePoint_eq (e : Edge G) (i : ℕ) (hi : i ≤ (C e).n) :
    chainNodePoint C (chainNode C e i) = (C e).f i := by
  by_cases h0 : i=0
  · subst i
    rw [chainNode_zero]
    exact ((C e).start_eq.trans (D.curve_start e)).symm
  by_cases hn : i=(C e).n
  · subst i
    rw [chainNode_last]
    exact ((C e).finish_eq.trans (D.curve_finish e)).symm
  rw [chainNode_inner C e i (by omega) (by omega)]
  rfl

theorem chainNode_injective_on (e : Edge G) :
    Set.InjOn (chainNode C e) (Set.Iic (C e).n) := by
  intro i hi j hj he
  change i ≤ (C e).n at hi
  change j ≤ (C e).n at hj
  rcases eq_or_lt_of_le (Nat.zero_le i) with hi0 | hi0 <;>
    rcases eq_or_lt_of_le (Nat.zero_le j) with hj0 | hj0
  · omega
  · subst i
    rw [chainNode_zero] at he
    rcases eq_or_lt_of_le hj with hjn | hjn
    · rw [hjn,chainNode_last] at he
      exact False.elim (e.source_ne_target (Sum.inl.inj he))
    · rw [chainNode_inner C e j hj0 hjn] at he
      contradiction
  · subst j
    rw [chainNode_zero] at he
    rcases eq_or_lt_of_le hi with hin | hin
    · rw [hin,chainNode_last] at he
      exact False.elim (e.source_ne_target (Sum.inl.inj he).symm)
    · rw [chainNode_inner C e i hi0 hin] at he
      contradiction
  · rcases eq_or_lt_of_le hi with hin | hin <;> rcases eq_or_lt_of_le hj with hjn | hjn
    · omega
    · rw [hin,chainNode_last,chainNode_inner C e j hj0 hjn] at he
      contradiction
    · rw [hjn,chainNode_last,chainNode_inner C e i hi0 hin] at he
      contradiction
    · rw [chainNode_inner C e i hi0 hin,chainNode_inner C e j hj0 hjn] at he
      have h := Sum.inr.inj he
      cases h
      rfl

theorem chainNode_eq_vertex_iff (e : Edge G) (i : ℕ) (hi : i ≤ (C e).n) (v : V) :
    chainNode C e i = Sum.inl v ↔
      (i=0 ∧ v=e.source) ∨ (i=(C e).n ∧ v=e.target) := by
  by_cases h0 : i=0
  · subst i
    simp [chainNode_zero,(C e).n_pos.ne',eq_comm]
  by_cases hn : i=(C e).n
  · subst i
    simp [chainNode_last,(C e).n_pos.ne',eq_comm]
  rw [chainNode_inner C e i (by omega) (by omega)]
  simp [h0,hn]

theorem common_chainNode_is_vertex (e f : Edge G) (hef : e ≠ f)
    (i j : ℕ) (hi : i ≤ (C e).n) (hj : j ≤ (C f).n)
    (he : chainNode C e i = chainNode C f j) :
    ∃ v : V, chainNode C e i = Sum.inl v ∧ chainNode C f j = Sum.inl v := by
  by_cases h0 : i=0
  · refine ⟨e.source,?_,?_⟩
    · rw [h0,chainNode_zero]
    · rw [← he,h0,chainNode_zero]
  by_cases hn : i=(C e).n
  · refine ⟨e.target,?_,?_⟩
    · rw [hn,chainNode_last]
    · rw [← he,hn,chainNode_last]
  rw [chainNode_inner C e i (by omega) (by omega)] at he
  by_cases j0 : j=0
  · rw [j0,chainNode_zero] at he; contradiction
  by_cases jn : j=(C f).n
  · rw [jn,chainNode_last] at he; contradiction
  rw [chainNode_inner C f j (by omega) (by omega)] at he
  exact False.elim (hef (congrArg Sigma.fst (Sum.inr.inj he)))

/-- A vertex of the graph lying on a segment of a simple chain
is one of the corresponding segment's endpoint nodes. -/
theorem vertex_on_chainSegment_label (e : Edge G) (i : ℕ) (hi : i < (C e).n)
    (v : V) (hv : D.vertexPoint v ∈ closedSegment ((C e).f i) ((C e).f (i+1))) :
    chainNode C e i = Sum.inl v ∨ chainNode C e (i+1) = Sum.inl v := by
  have htr : D.vertexPoint v ∈ (D.curve e).closedTrace := by
    rw [(C e).trace_eq]
    exact ⟨i,hi,hv⟩
  obtain ⟨t,ht,he⟩ := htr
  rcases eq_or_lt_of_le ht.1 with ht0 | ht0
  · have hstart : D.vertexPoint v = (D.curve e).start := by
      rw [← he,← ht0]; rfl
    have hvsrc : v = e.source := D.vertexPoint_injective (hstart.trans (D.curve_start e))
    have hi0 : i=0 := by
      by_contra hn
      exact (C e).start_notMem_later_segment i (Nat.pos_of_ne_zero hn) hi (hstart ▸ hv)
    left
    rw [hi0,chainNode_zero,hvsrc]
  rcases eq_or_lt_of_le ht.2 with ht1 | ht1
  · have hfinish : D.vertexPoint v = (D.curve e).finish := by
      rw [← he,ht1]; rfl
    have hvtgt : v = e.target := D.vertexPoint_injective (hfinish.trans (D.curve_finish e))
    have hin : i+1=(C e).n := by
      by_contra hn
      exact (C e).finish_notMem_earlier_segment i (by omega) (hfinish ▸ hv)
    right
    rw [hin,chainNode_last,hvtgt]
  · exact False.elim (D.interior_curve_ne_vertex e v t ⟨ht0,ht1⟩ he)

theorem noncrossing_trace_meet_at_vertex (e f : Edge G) (hne : e ≠ f)
    (hn : ¬ D.Crosses e f) {z : Point}
    (he : z ∈ (D.curve e).closedTrace) (hf : z ∈ (D.curve f).closedTrace) :
    ∃ v, z = D.vertexPoint v := by
  obtain ⟨s,hs,he⟩ := he
  obtain ⟨t,ht,hf⟩ := hf
  rcases eq_or_lt_of_le hs.1 with hs0 | hs0
  · refine ⟨e.source,?_⟩
    rw [← he,← hs0]
    exact D.curve_start e
  rcases eq_or_lt_of_le hs.2 with hs1 | hs1
  · refine ⟨e.target,?_⟩
    rw [← he,hs1]
    exact D.curve_finish e
  rcases eq_or_lt_of_le ht.1 with ht0 | ht0
  · exact False.elim (D.interior_curve_ne_vertex e f.source s ⟨hs0,hs1⟩
      (he.trans (hf.symm.trans (by rw [← ht0]; exact D.curve_start f))))
  rcases eq_or_lt_of_le ht.2 with ht1 | ht1
  · exact False.elim (D.interior_curve_ne_vertex e f.target s ⟨hs0,hs1⟩
      (he.trans (hf.symm.trans (by rw [ht1]; exact D.curve_finish f))))
  exact False.elim (hn ⟨hne,s,t,⟨hs0,hs1⟩,⟨ht0,ht1⟩,he.trans hf.symm⟩)

theorem noncrossing_segment_disjoint_of_distinct_nodes (e f : Edge G)
    (hne : e ≠ f) (hn : ¬ D.Crosses e f) (i j : ℕ)
    (hi : i < (C e).n) (hj : j < (C f).n)
    (h00 : chainNode C e i ≠ chainNode C f j)
    (h01 : chainNode C e i ≠ chainNode C f (j+1))
    (h10 : chainNode C e (i+1) ≠ chainNode C f j)
    (h11 : chainNode C e (i+1) ≠ chainNode C f (j+1)) :
    Disjoint (closedSegment ((C e).f i) ((C e).f (i+1)))
      (closedSegment ((C f).f j) ((C f).f (j+1))) := by
  apply Set.disjoint_left.mpr
  intro z he hf
  have he' : z ∈ (D.curve e).closedTrace := by rw [(C e).trace_eq]; exact ⟨i,hi,he⟩
  have hf' : z ∈ (D.curve f).closedTrace := by rw [(C f).trace_eq]; exact ⟨j,hj,hf⟩
  obtain ⟨v,rfl⟩ := noncrossing_trace_meet_at_vertex e f hne hn he' hf'
  rcases vertex_on_chainSegment_label C e i hi v he with h | h <;>
    rcases vertex_on_chainSegment_label C f j hj v hf with h' | h'
  · exact h00 (h.trans h'.symm)
  · exact h01 (h.trans h'.symm)
  · exact h10 (h.trans h'.symm)
  · exact h11 (h.trans h'.symm)

end PSS.Topology
