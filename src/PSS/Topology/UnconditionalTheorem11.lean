module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PSS.Topology.ActualPairResources
public import PSS.Topology.NormalizedMeshSetup
public import PSS.Topology.OrderedActualTraversal
public import PSS.Topology.GlobalTraceCharging

@[expose] public section

set_option maxHeartbeats 600000

noncomputable section

namespace PSS.Topology

namespace NormalizedMeshCtx

section

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
  {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
  (ctx : NormalizedMeshCtx D C F)

lemma hit_ext {a b : ctx.Hit} (h1 : a.1 = b.1) (h2 : a.2.val = b.2.val) : a = b := by
  rcases a with ⟨e₁, j₁⟩
  rcases b with ⟨e₂, j₂⟩
  dsimp only at h1 h2
  subst h1
  exact congrArg (Sigma.mk e₁) (Fin.ext h2)

lemma successorCurve_congr
    {q₁ q₂ : ctx.DSide} {h₁ h₂ : ctx.Hit}
    {hq₁ : ctx.onSide q₁ h₁} {hq₂ : ctx.onSide q₂ h₂} {b : Edge G}
    (hqeq : q₁ = q₂) (hheq : h₁ = h₂)
    (hb : SuccessorCurve (ctx.sideSystem q₁) ⟨h₁, hq₁⟩ b) :
    SuccessorCurve (ctx.sideSystem q₂) ⟨h₂, hq₂⟩ b := by
  subst hqeq hheq
  exact hb

/-- Successor-curve label assigned to a traversal hit `h` along its forward-oriented side. -/
def hitLabel (h : ctx.Hit) : Option (Edge G) :=
  @dite _
    (∃ y, (ctx.sideSystem (ctx.fwdSide h)).IsSuccessorRecovery ⟨h, ctx.fwdSide_onSide h⟩ y)
    (Classical.dec _)
    (fun hex => some ((ctx.sideSystem (ctx.fwdSide h)).edge (Classical.choose hex)))
    (fun _ => none)

theorem hitLabel_eq_some_iff (h : ctx.Hit) (b : Edge G) :
    ctx.hitLabel h = some b ↔
      SuccessorCurve (ctx.sideSystem (ctx.fwdSide h)) ⟨h, ctx.fwdSide_onSide h⟩ b := by
  unfold hitLabel
  by_cases hex :
      ∃ y, (ctx.sideSystem (ctx.fwdSide h)).IsSuccessorRecovery ⟨h, ctx.fwdSide_onSide h⟩ y
  · simp only [hex, ↓reduceDIte]
    constructor
    · intro hb
      exact ⟨Classical.choose hex, Classical.choose_spec hex, Option.some.inj hb⟩
    · intro hb
      exact congrArg some
        (successorCurve_unique (ctx.sideSystem (ctx.fwdSide h)) ⟨h, ctx.fwdSide_onSide h⟩
          ⟨Classical.choose hex, Classical.choose_spec hex, rfl⟩ hb)
  · simp only [hex, ↓reduceDIte]
    constructor
    · intro h; cases h
    · rintro ⟨y, hy, _⟩; exact False.elim (hex ⟨y, hy⟩)

theorem hitLabel_eq_none_iff (h : ctx.Hit) :
    ctx.hitLabel h = none ↔
      ¬ ∃ y, (ctx.sideSystem (ctx.fwdSide h)).IsSuccessorRecovery ⟨h, ctx.fwdSide_onSide h⟩ y := by
  unfold hitLabel
  by_cases hex :
      ∃ y, (ctx.sideSystem (ctx.fwdSide h)).IsSuccessorRecovery ⟨h, ctx.fwdSide_onSide h⟩ y
  · simp [hex]
  · simp [hex]

/-- Concrete trace of an edge `e` through the normalized maximal mesh. -/
def actualTrace (e : Edge G) : ctx.actualPairResources.Trace e where
  m := (ctx.W e).m + 1
  labels j := ctx.hitLabel ⟨e, j⟩
  start_incidence b hlbl := by
    let h₀ : ctx.Hit := ⟨e, 0⟩
    let q₀ : ctx.DSide := ctx.fwdSide h₀
    have hq₀ : ctx.onSide q₀ h₀ := ctx.fwdSide_onSide h₀
    have hfwd₀ : ctx.goingFwd q₀ h₀ = true := ctx.fwdSide_goingFwd h₀
    have hnh₀ : ¬ q₀.isInnerHoleEntry := by
      intro hin
      have hfalse := ctx.goingFwd_of_innerHole_zero hq₀ hin
      rw [hfwd₀] at hfalse; cases hfalse
    rcases (ctx.idx_zero_rev_innerHole_and_fwd hq₀ hnh₀).1 with ⟨v, r, hj, hi⟩
    change q₀.j = (some v, r) at hj
    change q₀.i = (some v, r + 1) at hi
    have on_bd : ∀ {x : ctx.Hit}, ctx.onSide q₀ x → ctx.pt x ∈ ctx.T.boundarySide (some v, r) := by
      intro x hx
      have hx' : ctx.pt x ∈ closedSegment (ctx.T.corner q₀.i) (ctx.T.corner q₀.j) := hx
      rwa [hi, hj, closedSegment_symm] at hx'
    have hv : v = e.source := by
      rcases ctx.onSide_innerHole_endpoint (on_bd hq₀) with ⟨hv, -⟩ | ⟨-, hlast⟩
      · exact hv
      · have := congrArg Fin.val hlast; simp at this
    subst hv
    rcases (ctx.hitLabel_eq_some_iff h₀ b).mp hlbl with ⟨⟨⟨e', idx'⟩, hy_on⟩, hy_succ, hy_edge⟩
    have he' : e' = b := hy_edge
    subst he'
    rcases ctx.onSide_innerHole_endpoint (on_bd hy_on) with ⟨hsrc, hidx0⟩ | ⟨htgt, -⟩
    · refine ⟨?_, Or.inl hsrc.symm⟩
      intro hbe; subst hbe hidx0
      exact lt_irrefl _ hy_succ.2.1
    · refine ⟨?_, Or.inr htgt.symm⟩
      intro hbe; rw [hbe] at htgt
      exact (Edge.source_lt_target _).ne htgt
  finish_incidence b hlbl := by
    let hL : ctx.Hit := ⟨e, Fin.last ((ctx.W e).m + 1)⟩
    let qL : ctx.DSide := ctx.fwdSide hL
    have hqL : ctx.onSide qL hL := ctx.fwdSide_onSide hL
    have hfwdL : ctx.goingFwd qL hL = true := ctx.fwdSide_goingFwd hL
    have hinL : qL.isInnerHoleEntry := by
      by_contra hnh
      have hfalse := (ctx.idx_last_rev_innerHole_and_bwd hqL hnh).2
      rw [hfwdL] at hfalse; cases hfalse
    rcases hinL with ⟨v, r, hi, hj⟩
    have on_bd : ∀ {x : ctx.Hit}, ctx.onSide qL x → ctx.pt x ∈ ctx.T.boundarySide (some v, r) := by
      intro x hx
      have hx' : ctx.pt x ∈ closedSegment (ctx.T.corner qL.i) (ctx.T.corner qL.j) := hx
      rwa [hi, hj] at hx'
    have hv : v = e.target := by
      rcases ctx.onSide_innerHole_endpoint (on_bd hqL) with ⟨-, h0⟩ | ⟨hv, -⟩
      · have := congrArg Fin.val h0; simp at this
      · exact hv
    subst hv
    rcases (ctx.hitLabel_eq_some_iff hL b).mp hlbl with ⟨⟨⟨e', idx'⟩, hy_on⟩, -, hy_edge⟩
    have he' : e' = b := hy_edge
    subst he'
    rcases ctx.onSide_innerHole_endpoint (on_bd hy_on) with ⟨hsrc, -⟩ | ⟨htgt, -⟩
    · exact Or.inl hsrc.symm
    · exact Or.inr htgt.symm
  absent_witness i hlbl :=
    ⟨⟨ctx.fwdSide ⟨e, i⟩, ⟨⟨⟨e, i⟩, ctx.fwdSide_onSide ⟨e, i⟩⟩,
      (ctx.hitLabel_eq_none_iff ⟨e, i⟩).mp hlbl⟩⟩, rfl⟩
  change_witness i hne_lbl hall := by
    let h₁ : ctx.Hit := ⟨e, i.castSucc⟩
    let h₂ : ctx.Hit := ⟨e, i.succ⟩
    cases hlbl₁ : ctx.hitLabel h₁ with
    | none => exact absurd hlbl₁ (hall i.castSucc)
    | some b₁ =>
      cases hlbl₂ : ctx.hitLabel h₂ with
      | none => exact absurd hlbl₂ (hall i.succ)
      | some b₂ =>
        have hne : b₁ ≠ b₂ := by
          intro heq
          apply hne_lbl
          change ctx.hitLabel h₁ = ctx.hitLabel h₂
          rw [hlbl₁, hlbl₂, heq]
        have hb₁ := (ctx.hitLabel_eq_some_iff h₁ b₁).mp hlbl₁
        have hb₂' := (ctx.hitLabel_eq_some_iff h₂ b₂).mp hlbl₂
        let q := ctx.fwdSide h₁
        have hq := ctx.fwdSide_onSide h₁
        have hfwd := ctx.fwdSide_goingFwd h₁
        have hnh := ctx.not_innerHole_of_fwd_lt_last hq hfwd i.isLt
        let sp := ctx.stepPos q h₁ hq hnh
        let q' := ctx.exitSide q hnh (ctx.not_outerHoleExit_of_onSide hq) sp.dir
        have hh' : sp.nextHit = h₂ := ctx.hit_ext sp.next_edge (sp.next_idx_of_fwd hfwd)
        have hqeq : ctx.fwdSide h₂ = q' :=
          (congrArg ctx.fwdSide hh'.symm).trans
            (ctx.fwdSide_unique sp.next_onSide (sp.next_goingFwd.trans hfwd)).symm
        have hb₂ := ctx.successorCurve_congr (hq₂ := sp.next_onSide) hqeq hh'.symm hb₂'
        exact ctx.exists_triangleWitness_of_step_switch q h₁ hq hnh b₁ b₂ hne hb₁ hb₂

theorem card_DSide_le_72_n (hn : 1 ≤ Fintype.card V) :
    Fintype.card ctx.DSide ≤ 72 * Fintype.card V := by
  have hcard : Fintype.card (Option V × Fin 3) = (Fintype.card V + 1) * 3 := by
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  have h1 := ctx.card_DSide_le
  omega

theorem card_meshFaces_le_12_n (hn : 1 ≤ Fintype.card V) :
    ctx.meshFaces.card ≤ 12 * Fintype.card V := by
  have hcard : Fintype.card (Option V × Fin 3) = (Fintype.card V + 1) * 3 := by
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  have h1 := ctx.card_meshFaces_le
  omega

end

theorem arithmetic_108_bound (n k r f : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hr : r ≤ 72 * n) (hf : f ≤ 12 * n) :
    (k - 1) * r + 6 * k ^ 2 * f ≤ 108 * k ^ 2 * n := by
  have _ := hn
  have hk_le : 2 * (k - 1) ≤ k ^ 2 := by
    rw [sq]
    calc 2 * (k - 1) ≤ k * (k - 1) := Nat.mul_le_mul_right _ hk
      _ ≤ k * k := Nat.mul_le_mul_left _ (Nat.sub_le k 1)
  calc (k - 1) * r + 6 * k ^ 2 * f
      ≤ (k - 1) * (72 * n) + 6 * k ^ 2 * (12 * n) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hr) (Nat.mul_le_mul_left _ hf)
    _ = 2 * (k - 1) * (36 * n) + 72 * k ^ 2 * n := by ring
    _ ≤ k ^ 2 * (36 * n) + 72 * k ^ 2 * n :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hk_le) _
    _ = 108 * k ^ 2 * n := by ring

section

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
  {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
  (ctx : NormalizedMeshCtx D C F)

theorem edgeCount_le_108_k2_n {k : ℕ} (hn : 1 ≤ Fintype.card V)
    (hQ : ctx.X.val.IsKQuasiplanar k) :
    edgeCount G ≤ 108 * k ^ 2 * Fintype.card V := by
  have hbound := ctx.actualPairResources.edge_bound_of_traces hQ.1 hQ ctx.actualTrace
  rw [Fintype.card_coe] at hbound
  exact hbound.trans (arithmetic_108_bound _ k _ _ hn hQ.1
    (ctx.card_DSide_le_72_n hn) (ctx.card_meshFaces_le_12_n hn))

end

end NormalizedMeshCtx

/-- Unconditional general topological PSS theorem (`arXiv:2611.21416`, Theorem 1.1)
with explicit constant `108`: every drawing of a finite simple graph by simple
topological arcs (allowing arbitrary multiple crossings between the same pair of
edges and crossings between adjacent edges, with crossing defined as non-endpoint
interior intersection `InteriorMeet`) that is `k`-quasiplanar (for any `k ≥ 2`)
has at most `108 * k^2 * |V|` edges. -/
theorem topological_quasiplanar_108_k2_n
    {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    (D : Drawing G) {k : ℕ} (hQ : D.IsKQuasiplanar k) :
    edgeCount G ≤ 108 * k ^ 2 * Fintype.card V := by
  by_cases hn0 : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    have : IsEmpty (Edge G) := ⟨fun e => isEmptyElim e.source⟩
    simp [edgeCount]
  · have hn : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero hn0
    obtain ⟨D₁, C, T, M, hB, hsub, hM, hcompat, hmax, -, X, hv, hcrossX, hg, hnc, hr⟩ :=
      GenericTriangleSystem.Drawing.exists_normalized_maximal_mesh D
    have hF : D₁.chainVertices C ⊆ D₁.meshForbiddenPoints C := fun _ h => Or.inl h
    let W := fun e => Classical.choice (T.exists_orderedCutTraversal M hB hsub X hv hg hF e)
    let ctx : NormalizedMeshCtx D₁ C (D₁.meshForbiddenPoints C) :=
      { T := T, M := M, hB := hB, hM := hM, hsub := hsub, hcompat := hcompat, hmax := hmax,
        X := X, hv := hv, hg := hg, hn := hnc, hF := hF, hr := hr, W := W }
    exact ctx.edgeCount_le_108_k2_n hn (isKQuasiplanar_of_crosses_imp hcrossX hQ)

/-- `edgeCount G` coincides with Mathlib's undirected edge cardinality `G.edgeFinset.card`. -/
theorem edgeCount_eq_card_edgeFinset
    {V : Type*} [LinearOrder V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeCount G = G.edgeFinset.card := by
  let f : Edge G → {e // e ∈ G.edgeFinset} :=
    fun x => ⟨s(x.1.1, x.1.2), SimpleGraph.mem_edgeFinset.mpr x.2.2⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨a, b⟩, hab, _⟩ ⟨⟨c, d⟩, hcd, _⟩ h
      have hs : s(a, b) = s(c, d) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hab (not_lt.mpr (le_of_lt hcd))
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hlt | hgt
        · exact ⟨⟨(u, v), hlt, hadj⟩, rfl⟩
        · exact ⟨⟨(v, u), hgt, hadj.symm⟩, Subtype.ext (Sym2.eq_swap)⟩
  calc edgeCount G = Fintype.card (Edge G) := rfl
    _ = Fintype.card {e // e ∈ G.edgeFinset} := Fintype.card_of_bijective hbij
    _ = G.edgeFinset.card := Fintype.card_coe _

/-- Unconditional `108 * k^2 * |V|` bound stated directly using Mathlib's `G.edgeFinset.card`. -/
theorem topological_quasiplanar_108_k2_n_edgeFinset
    {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : Drawing G) {k : ℕ} (hQ : D.IsKQuasiplanar k) :
    G.edgeFinset.card ≤ 108 * k ^ 2 * Fintype.card V :=
  edgeCount_eq_card_edgeFinset G ▸ topological_quasiplanar_108_k2_n D hQ

/-- Explicit-constant-180 corollary matching the pipeline's `180 * k^2 * |V|` bound. -/
theorem topological_quasiplanar_180_k2_n
    {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    (D : Drawing G) {k : ℕ} (hQ : D.IsKQuasiplanar k) :
    edgeCount G ≤ 180 * k ^ 2 * Fintype.card V := by
  have h := topological_quasiplanar_108_k2_n D hQ
  calc edgeCount G ≤ 108 * k ^ 2 * Fintype.card V := h
    _ = 108 * (k ^ 2 * Fintype.card V) := by ring
    _ ≤ 180 * (k ^ 2 * Fintype.card V) := Nat.mul_le_mul_right _ (by omega)
    _ = 180 * k ^ 2 * Fintype.card V := by ring

/-- Asymptotic `O(k^2 n)` form (uniform constant outside all graph/drawing/parameter
quantifiers, per universe level `u`) matching Theorem 1.1 of `arXiv:2611.21416`. -/
theorem topological_quasiplanar_uniform_O_k2_n.{u} :
    ∃ C : ℕ, ∀ {V : Type u} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
      (D : Drawing G) {k : ℕ}, D.IsKQuasiplanar k →
      edgeCount G ≤ C * k ^ 2 * Fintype.card V :=
  ⟨108, by intro V _ _ G D k hQ; exact topological_quasiplanar_108_k2_n D hQ⟩

/-- Pointwise `∃ C` form retained for interface compatibility (see
`topological_quasiplanar_uniform_O_k2_n` and `topological_quasiplanar_108_k2_n`
for the uniform constant `108`). -/
theorem topological_quasiplanar_O_k2_n
    {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    (D : Drawing G) {k : ℕ} (hQ : D.IsKQuasiplanar k) :
    ∃ C : ℕ, edgeCount G ≤ C * k ^ 2 * Fintype.card V :=
  ⟨108, topological_quasiplanar_108_k2_n D hQ⟩

/-- Concrete unconditional bounds for `k = 2, 3, 4, 5`. -/
theorem topological_quasiplanar_small_k
    {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    (D : Drawing G) :
    (D.IsKQuasiplanar 2 → edgeCount G ≤ 432 * Fintype.card V) ∧
    (D.IsKQuasiplanar 3 → edgeCount G ≤ 972 * Fintype.card V) ∧
    (D.IsKQuasiplanar 4 → edgeCount G ≤ 1728 * Fintype.card V) ∧
    (D.IsKQuasiplanar 5 → edgeCount G ≤ 2700 * Fintype.card V) :=
  ⟨fun h => by simpa only [Nat.reducePow, Nat.reduceMul] using topological_quasiplanar_108_k2_n D h,
   fun h => by simpa only [Nat.reducePow, Nat.reduceMul] using topological_quasiplanar_108_k2_n D h,
   fun h => by simpa only [Nat.reducePow, Nat.reduceMul] using topological_quasiplanar_108_k2_n D h,
   fun h => by simpa only [Nat.reducePow, Nat.reduceMul] using topological_quasiplanar_108_k2_n D h⟩

end PSS.Topology
