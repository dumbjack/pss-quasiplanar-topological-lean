module

public import PSS.Topology.GlobalTraceCharging

@[expose] public section

namespace PSS.Topology
namespace PairResources

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V} {D : Drawing G}
variable {R T : Type*} {E : R → Type*} [∀ r, Fintype (E r)]
variable (P : PairResources D R T E)

/-- Label sequence extracted from a finite sequence of crossing events and a per-event
recovery-label map. -/
def labelsOfEvents (m : ℕ) (ev : Fin (m + 1) → Σ r, E r)
    (nextEdge : (Σ r, E r) → Option (Edge G)) : Fin (m + 1) → Option (Edge G) :=
  fun i => nextEdge (ev i)

@[simp]
theorem labelsOfEvents_eq_none_iff
    {m : ℕ} (ev : Fin (m + 1) → Σ r, E r)
    (nextEdge : (Σ r, E r) → Option (Edge G)) (i : Fin (m + 1)) :
    labelsOfEvents (G := G) m ev nextEdge i = none ↔ nextEdge (ev i) = none :=
  Iff.rfl

/-- An event without an `IsSuccessorRecovery` successor yields a `SideWitness`
projecting to its edge `a`. -/
theorem absent_implies_sideWitness
    {a : Edge G} (e : Σ r, E r)
    (hedge : (P.system e.1).edge e.2 = a)
    (hno : ¬ ∃ y, (P.system e.1).IsSuccessorRecovery e.2 y) :
    ∃ w : Σ r, P.SideWitness r, P.project (.inl w) = a := by
  refine ⟨⟨e.1, ⟨e.2, hno⟩⟩, ?_⟩
  simpa [PairResources.project] using hedge

/-- A switching witness on side pair `(t, i)` yields a `TriangleWitness`
projecting to its edge `a`. -/
theorem pairWitness_projects_to
    {a : Edge G} (t : T) (i : Fin 6)
    (x : {x // x ∈ (P.pair t i).F})
    (hsw : (P.pair t i).Switch x)
    (hedge : (P.system (P.sideA t i)).edge x.1 = a) :
    ∃ w : Σ t, P.TriangleWitness t, P.project (.inr w) = a := by
  refine ⟨⟨t, ⟨i, ⟨x, hsw⟩⟩⟩, ?_⟩
  simpa [PairResources.project] using hedge

private theorem const_of_forall_step_eq
    {α : Type*} {m : ℕ} (f : Fin (m + 1) → α)
    (hstep : ∀ i : Fin m, f i.castSucc = f i.succ) :
    ∀ j : Fin (m + 1), f j = f 0 := by
  intro j
  refine Fin.induction ?_ ?_ j
  · rfl
  · intro i ih
    exact (hstep i).symm.trans ih

/-- If a label sequence has no `none` entries and satisfies `start_incidence` and
`finish_incidence`, then some adjacent step must change label. -/
theorem exists_change_of_labels_ne_none
    {a : Edge G} {m : ℕ} (labels : Fin (m + 1) → Option (Edge G))
    (hstart : ∀ b, labels 0 = some b →
      b ≠ a ∧ (b.source = a.source ∨ b.target = a.source))
    (hfinish : ∀ b, labels (Fin.last m) = some b →
      b.source = a.target ∨ b.target = a.target)
    (hno_none : ∀ j, labels j ≠ none)
    (h_edge_eq : ∀ b : Edge G,
      (b.source = a.source ∨ b.target = a.source) →
      (b.source = a.target ∨ b.target = a.target) → b = a) :
    ∃ i : Fin m, labels i.castSucc ≠ labels i.succ := by
  classical
  by_contra h
  push Not at h
  have hconst : labels (Fin.last m) = labels 0 :=
    const_of_forall_step_eq labels h (Fin.last m)
  cases h0 : labels 0 with
  | none => exact hno_none 0 h0
  | some b =>
    have hlast : labels (Fin.last m) = some b := hconst.trans h0
    have ⟨hb_ne, hb_src⟩ := hstart b h0
    have hb_tgt := hfinish b hlast
    exact hb_ne (h_edge_eq b hb_src hb_tgt)

/-- Every `P.Trace a` yields a witness in `P.Witness` projecting to `a`. -/
theorem Trace.exists_witness
    {a : Edge G} (tr : P.Trace a)
    (h_edge_eq : ∀ b : Edge G,
      (b.source = a.source ∨ b.target = a.source) →
      (b.source = a.target ∨ b.target = a.target) → b = a) :
    ∃ w : P.Witness, P.project w = a := by
  classical
  by_cases hnone : ∃ j, tr.labels j = none
  · rcases hnone with ⟨j, hj⟩
    rcases tr.absent_witness j hj with ⟨w, hw⟩
    exact ⟨.inl w, hw⟩
  · have hno : ∀ j, tr.labels j ≠ none := fun j hj => hnone ⟨j, hj⟩
    rcases exists_change_of_labels_ne_none tr.labels
        tr.start_incidence tr.finish_incidence hno h_edge_eq with ⟨i, hi⟩
    rcases tr.change_witness i hi hno with ⟨w, hw⟩
    exact ⟨.inr w, hw⟩

/-- Construct a `P.Trace a` from a finite event sequence, a recovery-label map,
and per-step triangle edge-pair witness extractors. -/
def mkTraceFromEvents {a : Edge G}
    (m : ℕ)
    (ev : Fin (m + 1) → Σ r, E r)
    (hedge : ∀ i, (P.system (ev i).1).edge (ev i).2 = a)
    (nextEdge : (Σ r, E r) → Option (Edge G))
    (stepTri : Fin m → Σ t, Fin 6)
    (hstart : ∀ b, nextEdge (ev 0) = some b →
      b ≠ a ∧ (b.source = a.source ∨ b.target = a.source))
    (hfinish : ∀ b, nextEdge (ev (Fin.last m)) = some b →
      b.source = a.target ∨ b.target = a.target)
    (habsent : ∀ i, nextEdge (ev i) = none →
      ¬ ∃ y, (P.system (ev i).1).IsSuccessorRecovery (ev i).2 y)
    (hchange : ∀ i : Fin m, nextEdge (ev i.castSucc) ≠ nextEdge (ev i.succ) →
      (∀ j, nextEdge (ev j) ≠ none) →
      ∃ x : {x // x ∈ (P.pair (stepTri i).1 (stepTri i).2).F},
        (P.pair (stepTri i).1 (stepTri i).2).Switch x ∧
        (P.system (P.sideA (stepTri i).1 (stepTri i).2)).edge x.1 = a) :
    P.Trace a where
  m := m
  labels := labelsOfEvents (G := G) m ev nextEdge
  start_incidence := hstart
  finish_incidence := hfinish
  absent_witness := by
    intro i hi
    exact P.absent_implies_sideWitness (ev i) (hedge i) (habsent i hi)
  change_witness := by
    intro i hi hno
    rcases hchange i hi hno with ⟨x, hsw, hxedge⟩
    exact P.pairWitness_projects_to (stepTri i).1 (stepTri i).2 x hsw hxedge

/-- Packaged local event-sequence data sufficient to build a `P.Trace a`. -/
structure EventTraceData (a : Edge G) where
  m : ℕ
  ev : Fin (m + 1) → Σ r, E r
  hedge : ∀ i, (P.system (ev i).1).edge (ev i).2 = a
  nextEdge : (Σ r, E r) → Option (Edge G)
  stepTri : Fin m → Σ t, Fin 6
  hstart : ∀ b, nextEdge (ev 0) = some b →
    b ≠ a ∧ (b.source = a.source ∨ b.target = a.source)
  hfinish : ∀ b, nextEdge (ev (Fin.last m)) = some b →
    b.source = a.target ∨ b.target = a.target
  habsent : ∀ i, nextEdge (ev i) = none →
    ¬ ∃ y, (P.system (ev i).1).IsSuccessorRecovery (ev i).2 y
  hchange : ∀ i : Fin m, nextEdge (ev i.castSucc) ≠ nextEdge (ev i.succ) →
    (∀ j, nextEdge (ev j) ≠ none) →
    ∃ x : {x // x ∈ (P.pair (stepTri i).1 (stepTri i).2).F},
      (P.pair (stepTri i).1 (stepTri i).2).Switch x ∧
      (P.system (P.sideA (stepTri i).1 (stepTri i).2)).edge x.1 = a

/-- Convert packaged `EventTraceData` into a `P.Trace a`. -/
def EventTraceData.toTrace {a : Edge G} (d : P.EventTraceData a) : P.Trace a :=
  P.mkTraceFromEvents d.m d.ev d.hedge d.nextEdge d.stepTri
    d.hstart d.hfinish d.habsent d.hchange

/-- Lift per-edge `EventTraceData` to an edge-count bound via any trace-based bound
(such as `P.edge_bound_of_traces`). -/
theorem edge_bound_of_eventTraces [Fintype V]
    {B : ℕ}
    (hdata : ∀ a : Edge G, P.EventTraceData a)
    (htraces_bound : (∀ a : Edge G, P.Trace a) → edgeCount G ≤ B) :
    edgeCount G ≤ B :=
  htraces_bound (fun a => (hdata a).toTrace)

end PairResources
end PSS.Topology
