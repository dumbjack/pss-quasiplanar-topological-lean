module

public import PSS.Topology.TrianglePairCharging

@[expose] public section

noncomputable section
namespace PSS.Topology
open TwoOrderCrossingSystem

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V}
variable {D : Drawing G}

/-- The successor curve, if it exists, is unique. -/
theorem successorCurve_unique {α : Type*} [Fintype α]
    (S : TwoOrderCrossingSystem D α) (x : α) {b c : Edge G}
    (hb : SuccessorCurve S x b) (hc : SuccessorCurve S x c) : b = c := by
  obtain ⟨y,hy,hyb⟩ := hb
  obtain ⟨z,hz,hzc⟩ := hc
  have he := S.successor_unique hy hz
  exact hyb.symm.trans ((congrArg S.edge he).trans hzc)

/-- Two canonical edges with both endpoint vertices in common are equal. -/
theorem edge_eq_of_both_endpoints (a b : Edge G)
    (hs : b.source = a.source ∨ b.target = a.source)
    (ht : b.source = a.target ∨ b.target = a.target) : a = b := by
  have ha := a.source_lt_target
  have hb := b.source_lt_target
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · exact False.elim ((ne_of_lt ha) (hs.symm.trans ht))
  · apply Subtype.ext
    exact Prod.ext hs.symm ht.symm
  · exact False.elim (lt_asymm ha (by simpa [hs,ht] using hb))
  · exact False.elim ((ne_of_lt ha) (hs.symm.trans ht))

/-- A finite sequence constant across consecutive pairs is constant. -/
theorem fin_path_constant {C : Type*} {m : ℕ} (f : Fin (m+1) → C)
    (h : ∀ i : Fin m, f i.castSucc = f i.succ) :
    ∀ i : Fin (m+1), f i = f 0 := by
  intro i
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih => exact (h j).symm.trans ih

/-- Coverage of a curve by an absent successor or a successor change.
The endpoint conditions are precisely the incidence properties of the
boundary triangles in the original argument. -/
theorem trace_has_charge (a : Edge G) (m : ℕ)
    (labels : Fin (m+1) → Option (Edge G))
    (hstart : ∀ b, labels 0 = some b →
      b ≠ a ∧ (b.source = a.source ∨ b.target = a.source))
    (hfinish : ∀ b, labels (Fin.last m) = some b →
      b.source = a.target ∨ b.target = a.target) :
    (∃ i, labels i = none) ∨
      (∃ i : Fin m, labels i.castSucc ≠ labels i.succ) := by
  by_contra! hn
  have hconst := fin_path_constant labels hn.2
  cases he : labels 0 with
  | none => exact hn.1 0 he
  | some b =>
    have hs := hstart b he
    have ht := hfinish b ((hconst (Fin.last m)).trans he)
    exact hs.1 (edge_eq_of_both_endpoints a b hs.2 ht).symm

/-- Abstract counting of edge charges using finite witness families;
several witnesses may correspond to the same original edge. -/
theorem card_le_of_witness_surjective {C W : Type*}
    [Fintype C] [Fintype W] (project : W → C)
    (hcover : ∀ c, ∃ w, project w = c) :
    Fintype.card C ≤ Fintype.card W := by
  exact Fintype.card_le_of_surjective project hcover

/-- The pair systems and event spaces associated with the oriented sides
and the six pairs of each triangle. Actual construction from a drawing
is still required. -/
structure PairResources (D : Drawing G) (R T : Type*) (E : R → Type*)
    [∀ r, Fintype (E r)] where
  system : ∀ r, TwoOrderCrossingSystem D (E r)
  sideA : T → Fin 6 → R
  sideB : T → Fin 6 → R
  pair : ∀ t i, SidePairData (system (sideA t i)) (system (sideB t i))
  pair_condition : ∀ t i, (pair t i).PaperPairCondition

namespace PairResources
variable {R T : Type*} {E : R → Type*} [∀ r, Fintype (E r)]
variable (P : PairResources D R T E)

abbrev SideWitness (r : R) :=
  {x : E r // ¬ ∃ y, (P.system r).IsSuccessorRecovery x y}

abbrev PairWitness (t : T) (i : Fin 6) :=
  {x : {x // x ∈ (P.pair t i).F} // (P.pair t i).Switch x}

abbrev TriangleWitness (t : T) := Σ i, P.PairWitness t i

abbrev Witness := (Σ r, P.SideWitness r) ⊕ (Σ t, P.TriangleWitness t)

def project : P.Witness → Edge G
  | .inl ⟨r,x⟩ => (P.system r).edge x.1
  | .inr ⟨t,⟨i,x⟩⟩ => (P.system (P.sideA t i)).edge x.1.1

theorem side_witness_card (r : R) {k : ℕ} (hk : 2 ≤ k)
    (hQ : D.IsKQuasiplanar k) :
    Fintype.card (P.SideWitness r) ≤ k-1 :=
  (P.system r).card_no_successor_le hk ((P.system r).no_decreasing_sequence_of_quasiplanar hQ)

theorem triangle_witness_card (t : T) {k : ℕ} (hk : 2 ≤ k)
    (hQ : D.IsKQuasiplanar k) :
    Fintype.card (P.TriangleWitness t) ≤ 6*k^2 := by
  apply six_pair_card_le k
  intro i
  exact (P.pair t i).card_switch_paperPair (P.pair_condition t i) hk hQ

/-- Trace data include actual witness extraction from absent successors
and changed successors, not cardinal bounds. These correspondence fields
are geometric obligations, not consequences of bare continuity. -/
structure Trace (a : Edge G) where
  m : ℕ
  labels : Fin (m+1) → Option (Edge G)
  start_incidence : ∀ b, labels 0 = some b →
    b ≠ a ∧ (b.source = a.source ∨ b.target = a.source)
  finish_incidence : ∀ b, labels (Fin.last m) = some b →
    b.source = a.target ∨ b.target = a.target
  absent_witness : ∀ i, labels i = none →
    ∃ w : Σ r, P.SideWitness r, P.project (.inl w) = a
  change_witness : ∀ i : Fin m, labels i.castSucc ≠ labels i.succ →
    (∀ j, labels j ≠ none) →
    ∃ w : Σ t, P.TriangleWitness t, P.project (.inr w) = a

theorem trace_cover (a : Edge G) (W : P.Trace a) :
    ∃ w : P.Witness, P.project w = a := by
  by_cases h : ∃ i, W.labels i = none
  · obtain ⟨i,hi⟩ := h
    obtain ⟨w,hw⟩ := W.absent_witness i hi
    exact ⟨.inl w,hw⟩
  · have hne : ∀ i, W.labels i ≠ none := by simpa using h
    obtain ⟨i,hi⟩ := (trace_has_charge a W.m W.labels
      W.start_incidence W.finish_incidence).resolve_left h
    obtain ⟨w,hw⟩ := W.change_witness i hi hne
    exact ⟨.inr w,hw⟩

theorem witness_card_bound [Fintype R] [Fintype T]
    {k : ℕ} (hk : 2 ≤ k) (hQ : D.IsKQuasiplanar k) :
    Fintype.card P.Witness ≤
      (k-1)*Fintype.card R + (6*k^2)*Fintype.card T := by
  classical
  rw [Fintype.card_sum,Fintype.card_sigma,Fintype.card_sigma]
  apply Nat.add_le_add
  · calc
      ∑ r : R, Fintype.card (P.SideWitness r) ≤ ∑ _r : R, (k-1) :=
        Finset.sum_le_sum (fun r _ => P.side_witness_card r hk hQ)
      _ = (k-1)*Fintype.card R := by simp [Nat.mul_comm]
  · calc
      ∑ t : T, Fintype.card (P.TriangleWitness t) ≤ ∑ _t : T, 6*k^2 :=
        Finset.sum_le_sum (fun t _ => P.triangle_witness_card t hk hQ)
      _ = (6*k^2)*Fintype.card T := by simp [Nat.mul_comm]

theorem edge_bound_of_traces [Fintype V] [Fintype R] [Fintype T]
    {k : ℕ} (hk : 2 ≤ k) (hQ : D.IsKQuasiplanar k)
    (W : ∀ a : Edge G, P.Trace a) :
    edgeCount G ≤ (k-1)*Fintype.card R + (6*k^2)*Fintype.card T := by
  exact (card_le_of_witness_surjective P.project
    (fun a => P.trace_cover a (W a))).trans (P.witness_card_bound hk hQ)

end PairResources

/-- Conditional assembly of the explicit bound, using the actual
combinatorial charge witnesses rather than an assumed per-resource load.
The supplied trace and pair resources still require geometric realization. -/
theorem edge_bound_of_triangulation_traces
    {R T : Type*} [Fintype R] [Fintype T] {E : R → Type*}
    [∀ r, Fintype (E r)] [Fintype V]
    (P : PairResources D R T E) (k : ℕ) (hk : 2 ≤ k)
    (hQ : D.IsKQuasiplanar k)
    (W : ∀ a : Edge G, P.Trace a)
    (hn : 1 ≤ Fintype.card V)
    (hR : Fintype.card R ≤ 2 * (9 * Fintype.card V + 3))
    (hT : Fintype.card T ≤ 5 * Fintype.card V + 1) :
    edgeCount G ≤ 180 * k^2 * Fintype.card V := by
  let n := Fintype.card V
  have h := P.edge_bound_of_traces hk hQ W
  have hk' : k-1 ≤ 6*k^2 := by
    have h1 : k ≤ k*k := by
      calc
        k = k*1 := by simp
        _ ≤ k*k := Nat.mul_le_mul_left k (by omega)
    have h2 : k*k ≤ 6*(k*k) := by
      simpa using Nat.mul_le_mul_right (k*k) (show 1 ≤ 6 by omega)
    rw [pow_two]
    exact (Nat.sub_le _ _).trans (h1.trans h2)
  calc
    edgeCount G ≤ (k-1)*Fintype.card R + (6*k^2)*Fintype.card T := h
    _ ≤ (6*k^2)*Fintype.card R + (6*k^2)*Fintype.card T :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hk') _
    _ ≤ (6*k^2)*(2*(9*n+3)) + (6*k^2)*(5*n+1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hR) (Nat.mul_le_mul_left _ hT)
    _ = 6*k^2*(23*n+7) := by ring
    _ ≤ 180*k^2*n := paper_resource_count_bound n k hn

end PSS.Topology
