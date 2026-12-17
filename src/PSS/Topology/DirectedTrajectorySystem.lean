import PSS.Topology.DirectedMeshStep
import PSS.Topology.TrajectoryCrossingOrder
import PSS.Topology.TriangleDivergenceAll

set_option maxHeartbeats 600000

noncomputable section

namespace PSS.Topology

theorem isKQuasiplanar_of_crosses_imp
    {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    {D₁ D₀ : Drawing G} {k : ℕ}
    (himp : ∀ e f, D₁.Crosses e f → D₀.Crosses e f)
    (hQ : D₀.IsKQuasiplanar k) : D₁.IsKQuasiplanar k := by
  refine ⟨hQ.1, ?_⟩
  rintro ⟨f, hf, hcross⟩
  exact hQ.2 ⟨f, hf, fun i j hij => himp _ _ (hcross i j hij)⟩

namespace NormalizedMeshCtx

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
  {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
  (ctx : NormalizedMeshCtx D C F)

/-! ### Forward trajectory path and key via bounded recursion -/

private def fwdPathAux : ∀ (n : ℕ) (q : ctx.DSide) (h : ctx.Hit),
    ctx.onSide q h → ctx.remSteps q h ≤ n → TrajPath ctx.DSide
  | 0, q, h, hq, hle => by
    classical
    by_cases hh : q.isInnerHoleEntry
    · exact .apex q (ctx.pos q h hq)
    · exfalso
      have hst := (ctx.stepPos q h hq hh).next_remSteps
      omega
  | n + 1, q, h, hq, hle => by
    classical
    by_cases hh : q.isInnerHoleEntry
    · exact .apex q (ctx.pos q h hq)
    · let ho := ctx.not_outerHoleExit_of_onSide hq
      let st := ctx.stepPos q h hq hh
      exact .step q (ctx.pos q h hq) st.dir
        (fwdPathAux n (ctx.exitSide q hh ho st.dir) st.nextHit st.next_onSide
          (by have := st.next_remSteps; omega))

private theorem fwdPathAux_irrel : ∀ (n₁ n₂ : ℕ) (q : ctx.DSide) (h : ctx.Hit)
    (hq : ctx.onSide q h) (h₁ : ctx.remSteps q h ≤ n₁) (h₂ : ctx.remSteps q h ≤ n₂),
    ctx.fwdPathAux n₁ q h hq h₁ = ctx.fwdPathAux n₂ q h hq h₂
  | 0, 0, q, h, hq, h₁, h₂ => rfl
  | 0, n₂ + 1, q, h, hq, h₁, h₂ => by
    classical
    by_cases hh : q.isInnerHoleEntry
    · simp only [fwdPathAux, hh, ↓reduceDIte]
    · exfalso; have := (ctx.stepPos q h hq hh).next_remSteps; omega
  | n₁ + 1, 0, q, h, hq, h₁, h₂ => by
    classical
    by_cases hh : q.isInnerHoleEntry
    · simp only [fwdPathAux, hh, ↓reduceDIte]
    · exfalso; have := (ctx.stepPos q h hq hh).next_remSteps; omega
  | n₁ + 1, n₂ + 1, q, h, hq, h₁, h₂ => by
    classical
    by_cases hh : q.isInnerHoleEntry
    · simp only [fwdPathAux, hh, ↓reduceDIte]
    · simp only [fwdPathAux, hh, ↓reduceDIte]
      congr 1
      exact fwdPathAux_irrel n₁ n₂ _ _ _ _ _

def fwdPath (q : ctx.DSide) (h : ctx.Hit) (hq : ctx.onSide q h) : TrajPath ctx.DSide :=
  ctx.fwdPathAux (ctx.remSteps q h) q h hq le_rfl

theorem fwdPath_apex {q : ctx.DSide} {h : ctx.Hit} (hq : ctx.onSide q h)
    (hh : q.isInnerHoleEntry) :
    ctx.fwdPath q h hq = .apex q (ctx.pos q h hq) := by
  classical
  unfold fwdPath
  have gen : ∀ n (hle : ctx.remSteps q h ≤ n),
      ctx.fwdPathAux n q h hq hle = .apex q (ctx.pos q h hq) := by
    intro n hle; cases n <;> simp only [fwdPathAux, hh, ↓reduceDIte]
  exact gen _ le_rfl

theorem fwdPath_step {q : ctx.DSide} {h : ctx.Hit} (hq : ctx.onSide q h)
    (hnh : ¬ q.isInnerHoleEntry) :
    ctx.fwdPath q h hq =
      .step q (ctx.pos q h hq) (ctx.stepPos q h hq hnh).dir
        (ctx.fwdPath
          (ctx.exitSide q hnh (ctx.not_outerHoleExit_of_onSide hq) (ctx.stepPos q h hq hnh).dir)
          (ctx.stepPos q h hq hnh).nextHit
          (ctx.stepPos q h hq hnh).next_onSide) := by
  classical
  have hst := (ctx.stepPos q h hq hnh).next_remSteps
  have hpos : 0 < ctx.remSteps q h := by omega
  let m := ctx.remSteps q h - 1
  have hm : ctx.remSteps q h ≤ m + 1 := by omega
  rw [fwdPath, ctx.fwdPathAux_irrel (ctx.remSteps q h) (m + 1) q h hq le_rfl hm]
  simp only [fwdPathAux, hnh, ↓reduceDIte]
  congr 1
  exact ctx.fwdPathAux_irrel m _ _ _ _ _ le_rfl

def fwdKey (q : ctx.DSide) (h : ctx.Hit) (hq : ctx.onSide q h) : TrajKey :=
  (ctx.fwdPath q h hq).key

theorem fwdKey_injective (q : ctx.DSide) {h₁ h₂ : ctx.Hit}
    (hq₁ : ctx.onSide q h₁) (hq₂ : ctx.onSide q h₂)
    (heq : ctx.fwdKey q h₁ hq₁ = ctx.fwdKey q h₂ hq₂) : h₁ = h₂ := by
  suffices ∀ (n : ℕ) (q : ctx.DSide) (h₁ h₂ : ctx.Hit)
      (hq₁ : ctx.onSide q h₁) (hq₂ : ctx.onSide q h₂),
      ctx.remSteps q h₁ ≤ n →
      ctx.fwdKey q h₁ hq₁ = ctx.fwdKey q h₂ hq₂ → h₁ = h₂ from
    this (ctx.remSteps q h₁) q h₁ h₂ hq₁ hq₂ le_rfl heq
  intro n
  induction n with
  | zero =>
    intro q h₁ h₂ hq₁ hq₂ hle hk
    by_cases hh : q.isInnerHoleEntry
    · simp only [fwdKey, ctx.fwdPath_apex hq₁ hh, ctx.fwdPath_apex hq₂ hh, TrajPath.key,
        TrajKey.mk.injEq, true_and] at hk
      exact ctx.pos_injective hq₁ hq₂ hk
    · exfalso; have := (ctx.stepPos q h₁ hq₁ hh).next_remSteps; omega
  | succ n ih =>
    intro q h₁ h₂ hq₁ hq₂ hle hk
    by_cases hh : q.isInnerHoleEntry
    · simp only [fwdKey, ctx.fwdPath_apex hq₁ hh, ctx.fwdPath_apex hq₂ hh, TrajPath.key,
        TrajKey.mk.injEq, true_and] at hk
      exact ctx.pos_injective hq₁ hq₂ hk
    · simp only [fwdKey, ctx.fwdPath_step hq₁ hh, ctx.fwdPath_step hq₂ hh] at hk
      have hdir : (ctx.stepPos q h₁ hq₁ hh).dir = (ctx.stepPos q h₂ hq₂ hh).dir := by
        cases hd₁ : (ctx.stepPos q h₁ hq₁ hh).dir <;> cases hd₂ : (ctx.stepPos q h₂ hq₂ hh).dir
        · rfl
        · simp [hd₁, hd₂, TrajPath.key] at hk
        · simp [hd₁, hd₂, TrajPath.key] at hk
        · rfl
      have hstep : ∀ (d₁ d₂ : Bool) (h₁' h₂' : ctx.Hit)
          (ho₁ ho₂ : ¬ q.isOuterHoleExit)
          (hq₁' : ctx.onSide (ctx.exitSide q hh ho₁ d₁) h₁')
          (hq₂' : ctx.onSide (ctx.exitSide q hh ho₂ d₂) h₂'),
          d₁ = d₂ →
          (TrajPath.step q (ctx.pos q h₁ hq₁) d₁ (ctx.fwdPath _ h₁' hq₁')).key =
            (TrajPath.step q (ctx.pos q h₂ hq₂) d₂ (ctx.fwdPath _ h₂' hq₂')).key →
          ctx.remSteps (ctx.exitSide q hh ho₁ d₁) h₁' ≤ n →
          h₁' = h₂' := by
        rintro d₁ d₂ h₁' h₂' ho₁ ho₂ hq₁' hq₂' rfl hkk hrem
        apply ih (ctx.exitSide q hh ho₁ d₁) h₁' h₂' hq₁' hq₂' hrem
        cases d₁ <;> cases k₁ : ctx.fwdKey _ h₁' hq₁' <;> cases k₂ : ctx.fwdKey _ h₂' hq₂' <;>
          simp_all [fwdKey, TrajPath.key]
      have hnext := hstep _ _ _ _ _ _ _ _ hdir hk
        (by have := (ctx.stepPos q h₁ hq₁ hh).next_remSteps; omega)
      exact ctx.stepPos_injective hq₁ hq₂ hh hdir hnext

/-! ### Single-triangle divergence implies crossing -/

private theorem crosses_of_gap_meet
    (q : ctx.DSide) (hnh : ¬ q.isInnerHoleEntry)
    {h₁ h₂ : ctx.Hit} (hq₁ : ctx.onSide q h₁) (hq₂ : ctx.onSide q h₂) (hne : h₁ ≠ h₂)
    {u v : ℝ}
    (hu : u ∈ Set.Ioo ((ctx.W h₁.1).param (ctx.stepPos q h₁ hq₁ hnh).gapIdx.castSucc)
      ((ctx.W h₁.1).param (ctx.stepPos q h₁ hq₁ hnh).gapIdx.succ))
    (hv : v ∈ Set.Ioo ((ctx.W h₂.1).param (ctx.stepPos q h₂ hq₂ hnh).gapIdx.castSucc)
      ((ctx.W h₂.1).param (ctx.stepPos q h₂ hq₂ hnh).gapIdx.succ))
    (heq : (ctx.X.val.curve h₁.1).toFun u = (ctx.X.val.curve h₂.1).toFun v) :
    ctx.X.val.Crosses h₁.1 h₂.1 := by
  let st₁ := ctx.stepPos q h₁ hq₁ hnh
  let st₂ := ctx.stepPos q h₂ hq₂ hnh
  have hu01 : IsInteriorParam u :=
    ⟨((ctx.W h₁.1).hit st₁.gapIdx.castSucc).1.1.trans hu.1,
      hu.2.trans ((ctx.W h₁.1).hit st₁.gapIdx.succ).1.2⟩
  have hv01 : IsInteriorParam v :=
    ⟨((ctx.W h₂.1).hit st₂.gapIdx.castSucc).1.1.trans hv.1,
      hv.2.trans ((ctx.W h₂.1).hit st₂.gapIdx.succ).1.2⟩
  refine ⟨?_, u, v, hu01, hv01, heq⟩
  intro hedge
  rcases h₁ with ⟨e₁, i₁⟩
  rcases h₂ with ⟨e₂, i₂⟩
  dsimp only at hedge
  subst hedge
  have huv : u = v := (ctx.X.val.curve e₁).injective_on_unit
    (interiorParam_mem hu01) (interiorParam_mem hv01) heq
  subst huv
  have hg_eq : st₁.gapIdx = st₂.gapIdx := by
    have hlt1 : st₁.gapIdx.castSucc < st₂.gapIdx.succ :=
      (ctx.W e₁).param.lt_iff_lt.mp (hu.1.trans hv.2)
    have hlt2 : st₂.gapIdx.castSucc < st₁.gapIdx.succ :=
      (ctx.W e₁).param.lt_iff_lt.mp (hv.1.trans hu.2)
    have h1 : st₁.gapIdx.val < st₂.gapIdx.val + 1 := hlt1
    have h2 : st₂.gapIdx.val < st₁.gapIdx.val + 1 := hlt2
    exact Fin.ext (by omega)
  have hi_ne : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
  have mem1 : i₁ = st₁.gapIdx.castSucc ∨ i₁ = st₁.gapIdx.succ := by
    cases hf : ctx.goingFwd q ⟨e₁, i₁⟩
    · exact Or.inr (st₁.gap_endpoints_of_bwd hf).1
    · exact Or.inl (st₁.gap_endpoints_of_fwd hf).1
  have mem2 : i₂ = st₁.gapIdx.castSucc ∨ i₂ = st₁.gapIdx.succ := by
    cases hf : ctx.goingFwd q ⟨e₁, i₂⟩
    · exact Or.inr ((st₂.gap_endpoints_of_bwd hf).1.trans (congrArg Fin.succ hg_eq.symm))
    · exact Or.inl ((st₂.gap_endpoints_of_fwd hf).1.trans (congrArg Fin.castSucc hg_eq.symm))
  have hq₁_seg : (ctx.X.val.curve e₁).toFun ((ctx.W e₁).param i₁) ∈
      closedSegment (ctx.T.corner q.i) (ctx.T.corner q.j) := hq₁
  have hq₂_seg : (ctx.X.val.curve e₁).toFun ((ctx.W e₁).param i₂) ∈
      closedSegment (ctx.T.corner q.i) (ctx.T.corner q.j) := hq₂
  have hL : (ctx.X.val.curve e₁).toFun ((ctx.W e₁).param st₁.gapIdx.castSucc) ∈
      closedSegment (ctx.T.corner q.i) (ctx.T.corner q.j) := by
    rcases mem1 with h1 | h1 <;> rcases mem2 with h2 | h2
    · exact h1 ▸ hq₁_seg
    · exact h1 ▸ hq₁_seg
    · exact h2 ▸ hq₂_seg
    · exact absurd (h1.trans h2.symm) hi_ne
  have hR : (ctx.X.val.curve e₁).toFun ((ctx.W e₁).param st₁.gapIdx.succ) ∈
      closedSegment (ctx.T.corner q.i) (ctx.T.corner q.j) := by
    rcases mem1 with h1 | h1 <;> rcases mem2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hi_ne
    · exact h2 ▸ hq₂_seg
    · exact h1 ▸ hq₁_seg
    · exact h1 ▸ hq₁_seg
  have hface_q := ctx.leftCorner_emptyFace q hnh (ctx.not_outerHoleExit_of_onSide hq₁)
  have hreg_q := ctx.leftCorner_sub_meshRegion q hnh (ctx.not_outerHoleExit_of_onSide hq₁)
  have hne_q := hface_q.indices_ne ctx.T
  let ms : ctx.T.MeshTriangleSide ctx.M :=
    ⟨q.i, q.j, ctx.leftCorner q hnh (ctx.not_outerHoleExit_of_onSide hq₁),
     hne_q.1, hne_q.2.1, hne_q.2.2, hface_q.2.1, hreg_q⟩
  have h0 := ((ctx.W e₁).hit st₁.gapIdx.castSucc).1
  have h1 := ((ctx.W e₁).hit st₁.gapIdx.succ).1
  have hlt := (ctx.W e₁).param.strictMono (Fin.castSucc_lt_succ (i := st₁.gapIdx))
  exact (ctx.hr ms).false ⟨e₁,
    ⟨(ctx.W e₁).param st₁.gapIdx.castSucc, (ctx.W e₁).param st₁.gapIdx.succ, h0.1.le, hlt, h1.2.le⟩,
    h0.1, h1.2, hL, hR, st₁.gap_inside⟩

private def orientedArc (q : ctx.DSide) (h : ctx.Hit) : Arc :=
  if ctx.goingFwd q h = true then ctx.X.val.curve h.1 else reverseArc (ctx.X.val.curve h.1)

private def orientedLo {q : ctx.DSide} {h : ctx.Hit} {hnh ho}
    (st : ctx.StepResult q h hnh ho) : ℝ :=
  if ctx.goingFwd q h = true then (ctx.W h.1).param st.gapIdx.castSucc
  else 1 - (ctx.W h.1).param st.gapIdx.succ

private def orientedHi {q : ctx.DSide} {h : ctx.Hit} {hnh ho}
    (st : ctx.StepResult q h hnh ho) : ℝ :=
  if ctx.goingFwd q h = true then (ctx.W h.1).param st.gapIdx.succ
  else 1 - (ctx.W h.1).param st.gapIdx.castSucc

private theorem oriented_bounds {q : ctx.DSide} {h : ctx.Hit} {hnh ho}
    (st : ctx.StepResult q h hnh ho) :
    0 < ctx.orientedLo st ∧ ctx.orientedLo st < ctx.orientedHi st ∧ ctx.orientedHi st < 1 := by
  have ha := ((ctx.W h.1).hit st.gapIdx.castSucc).1
  have hb := ((ctx.W h.1).hit st.gapIdx.succ).1
  have hab := (ctx.W h.1).param.strictMono (Fin.castSucc_lt_succ (i := st.gapIdx))
  unfold orientedLo orientedHi
  cases hf : ctx.goingFwd q h
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨by linarith [hb.2], by linarith, by linarith [ha.1]⟩
  · simp only [↓reduceIte]
    exact ⟨ha.1, hab, hb.2⟩

private theorem oriented_start {q : ctx.DSide} {h : ctx.Hit} {hnh ho}
    (st : ctx.StepResult q h hnh ho) :
    (ctx.orientedArc q h).toFun (ctx.orientedLo st) = ctx.pt h := by
  unfold orientedArc orientedLo
  cases hf : ctx.goingFwd q h
  · simp only [Bool.false_eq_true, ↓reduceIte, reverseArc_toFun, sub_sub_cancel]
    have he := (st.gap_endpoints_of_bwd hf).1
    exact congrArg (fun j => (ctx.X.val.curve h.1).toFun ((ctx.W h.1).param j)) he.symm
  · simp only [↓reduceIte]
    have he := (st.gap_endpoints_of_fwd hf).1
    exact congrArg (fun j => (ctx.X.val.curve h.1).toFun ((ctx.W h.1).param j)) he.symm

private theorem oriented_finish {q : ctx.DSide} {h : ctx.Hit} {hnh ho}
    (st : ctx.StepResult q h hnh ho) :
    (ctx.orientedArc q h).toFun (ctx.orientedHi st) = ctx.pt st.nextHit := by
  unfold orientedArc orientedHi
  cases hf : ctx.goingFwd q h
  · simp only [Bool.false_eq_true, ↓reduceIte, reverseArc_toFun, sub_sub_cancel]
    have he := (st.gap_endpoints_of_bwd hf).2
    rw [he]; rfl
  · simp only [↓reduceIte]
    have he := (st.gap_endpoints_of_fwd hf).2
    rw [he]; rfl

private theorem oriented_inside {q : ctx.DSide} {h : ctx.Hit} {hnh ho}
    (st : ctx.StepResult q h hnh ho) :
    ∀ t ∈ Set.Ioo (ctx.orientedLo st) (ctx.orientedHi st),
      (ctx.orientedArc q h).toFun t ∈
        openTriangle (ctx.T.corner q.i) (ctx.T.corner q.j)
          (ctx.T.corner (ctx.leftCorner q hnh ho)) := by
  intro t ht
  unfold orientedArc orientedLo orientedHi at *
  cases hf : ctx.goingFwd q h
  · simp only [hf, Bool.false_eq_true, ↓reduceIte, reverseArc_toFun] at ht ⊢
    exact st.gap_inside (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · simp only [hf, ↓reduceIte] at ht ⊢
    exact st.gap_inside t ht

private theorem crosses_of_oriented_meet
    (q : ctx.DSide) (hnh : ¬ q.isInnerHoleEntry)
    {h₁ h₂ : ctx.Hit} (hq₁ : ctx.onSide q h₁) (hq₂ : ctx.onSide q h₂) (hne : h₁ ≠ h₂)
    {u v : ℝ}
    (hu : u ∈ Set.Ioo (ctx.orientedLo (ctx.stepPos q h₁ hq₁ hnh))
      (ctx.orientedHi (ctx.stepPos q h₁ hq₁ hnh)))
    (hv : v ∈ Set.Ioo (ctx.orientedLo (ctx.stepPos q h₂ hq₂ hnh))
      (ctx.orientedHi (ctx.stepPos q h₂ hq₂ hnh)))
    (heq : (ctx.orientedArc q h₁).toFun u = (ctx.orientedArc q h₂).toFun v) :
    ctx.X.val.Crosses h₁.1 h₂.1 := by
  unfold orientedArc orientedLo orientedHi at *
  cases hf₁ : ctx.goingFwd q h₁ <;> cases hf₂ : ctx.goingFwd q h₂ <;>
    simp only [hf₁, hf₂, Bool.false_eq_true, ↓reduceIte, reverseArc_toFun] at hu hv heq
  · exact ctx.crosses_of_gap_meet q hnh hq₁ hq₂ hne
      ⟨by linarith [hu.2], by linarith [hu.1]⟩ ⟨by linarith [hv.2], by linarith [hv.1]⟩ heq
  · exact ctx.crosses_of_gap_meet q hnh hq₁ hq₂ hne
      ⟨by linarith [hu.2], by linarith [hu.1]⟩ hv heq
  · exact ctx.crosses_of_gap_meet q hnh hq₁ hq₂ hne
      hu ⟨by linarith [hv.2], by linarith [hv.1]⟩ heq
  · exact ctx.crosses_of_gap_meet q hnh hq₁ hq₂ hne hu hv heq

private theorem pt_ne_corner (h : ctx.Hit) (c : GenericTriangleSystem.Corner (V := V)) :
    ctx.pt h ≠ ctx.T.corner c :=
  fun he => ctx.pt_notMem_corners h ⟨c, he.symm⟩

theorem fwdKey_reversal_crosses (q : ctx.DSide) {h₁ h₂ : ctx.Hit}
    (hq₁ : ctx.onSide q h₁) (hq₂ : ctx.onSide q h₂)
    (hpos : ctx.pos q h₁ hq₁ < ctx.pos q h₂ hq₂)
    (hkey : ctx.fwdKey q h₂ hq₂ < ctx.fwdKey q h₁ hq₁) :
    ctx.X.val.Crosses h₁.1 h₂.1 := by
  suffices ∀ (n : ℕ) (q : ctx.DSide) (h₁ h₂ : ctx.Hit)
      (hq₁ : ctx.onSide q h₁) (hq₂ : ctx.onSide q h₂),
      ctx.remSteps q h₁ ≤ n →
      ctx.pos q h₁ hq₁ < ctx.pos q h₂ hq₂ →
      ctx.fwdKey q h₂ hq₂ < ctx.fwdKey q h₁ hq₁ →
      ctx.X.val.Crosses h₁.1 h₂.1 from
    this (ctx.remSteps q h₁) q h₁ h₂ hq₁ hq₂ le_rfl hpos hkey
  intro n
  induction n with
  | zero =>
    intro q h₁ h₂ hq₁ hq₂ hle hp hk
    by_cases hh : q.isInnerHoleEntry
    · exfalso
      simp only [fwdKey, ctx.fwdPath_apex hq₁ hh, ctx.fwdPath_apex hq₂ hh, TrajPath.key,
        TrajKey.lt_iff] at hk
      rcases hk with hlex | ⟨-, hlt⟩
      · cases hlex with
        | rel h => exact absurd h (by decide)
        | cons h => cases h
      · linarith
    · exfalso; have := (ctx.stepPos q h₁ hq₁ hh).next_remSteps; omega
  | succ n ih =>
    intro q h₁ h₂ hq₁ hq₂ hle hp hk
    by_cases hh : q.isInnerHoleEntry
    · exfalso
      simp only [fwdKey, ctx.fwdPath_apex hq₁ hh, ctx.fwdPath_apex hq₂ hh, TrajPath.key,
        TrajKey.lt_iff] at hk
      rcases hk with hlex | ⟨-, hlt⟩
      · cases hlex with
        | rel h => exact absurd h (by decide)
        | cons h => cases h
      · linarith
    · have hne : h₁ ≠ h₂ := fun he => by subst he; exact lt_irrefl _ hp
      let ho := ctx.not_outerHoleExit_of_onSide hq₁
      let st₁ := ctx.stepPos q h₁ hq₁ hh
      let st₂ := ctx.stepPos q h₂ hq₂ hh
      let A := ctx.T.corner q.i
      let B := ctx.T.corner q.j
      let k := ctx.leftCorner q hh ho
      let C' := ctx.T.corner k
      have hd : triangleDet A B C' ≠ 0 := (ctx.leftCorner_emptyFace q hh ho).1.ne'
      have hb₁ := ctx.oriented_bounds st₁
      have hb₂ := ctx.oriented_bounds st₂
      have hs₁ := ctx.oriented_start st₁
      have hs₂ := ctx.oriented_start st₂
      have hf₁ := ctx.oriented_finish st₁
      have hf₂ := ctx.oriented_finish st₂
      have hi₁ := ctx.oriented_inside st₁
      have hi₂ := ctx.oriented_inside st₂
      have hord : (triangleChart A B C' hd ((ctx.orientedArc q h₁).toFun (ctx.orientedLo st₁))).1 <
          (triangleChart A B C' hd ((ctx.orientedArc q h₂).toFun (ctx.orientedLo st₂))).1 := by
        rw [hs₁, hs₂, ctx.pos_eq_chart_fst hq₁ C' hd, ctx.pos_eq_chart_fst hq₂ C' hd]
        exact hp
      have hk' := hk
      simp only [fwdKey, ctx.fwdPath_step hq₁ hh, ctx.fwdPath_step hq₂ hh] at hk'
      cases hd₁ : st₁.dir <;> cases hd₂ : st₂.dir
      · -- (false, false): both exit AC
        let qL := ctx.leftExitSide q hh ho
        have hq₁' : ctx.onSide qL st₁.nextHit := by
          have := st₁.next_onSide; simpa only [hd₁, exitSide, Bool.false_eq_true, ↓reduceIte] using this
        have hq₂' : ctx.onSide qL st₂.nextHit := by
          have := st₂.next_onSide; simpa only [hd₂, exitSide, Bool.false_eq_true, ↓reduceIte] using this
        have hkey' : ctx.fwdKey qL st₂.nextHit hq₂' < ctx.fwdKey qL st₁.nextHit hq₁' := by
          have hstep : ∀ (d₁ d₂ : Bool)
              (x₁ : ctx.onSide (ctx.exitSide q hh ho d₁) st₁.nextHit)
              (x₂ : ctx.onSide (ctx.exitSide q hh (ctx.not_outerHoleExit_of_onSide hq₂) d₂) st₂.nextHit),
              d₁ = false → d₂ = false →
              (TrajPath.step q (ctx.pos q h₂ hq₂) d₂ (ctx.fwdPath _ st₂.nextHit x₂)).key <
                (TrajPath.step q (ctx.pos q h₁ hq₁) d₁ (ctx.fwdPath _ st₁.nextHit x₁)).key →
              ctx.fwdKey qL st₂.nextHit hq₂' < ctx.fwdKey qL st₁.nextHit hq₁' := by
            rintro _ _ x₁ x₂ rfl rfl hlt
            simpa only [TrajPath.key, TrajKey.cons_lt_cons_iff, fwdKey, exitSide,
              Bool.false_eq_true, ↓reduceIte] using hlt
          exact hstep _ _ _ _ hd₁ hd₂ hk'
        rcases lt_trichotomy (ctx.pos qL st₁.nextHit hq₁') (ctx.pos qL st₂.nextHit hq₂') with hlt | heq | hgt
        · rw [← st₁.next_edge, ← st₂.next_edge]
          exact ih qL st₁.nextHit st₂.nextHit hq₁' hq₂'
            (by have := st₁.next_remSteps; simp only [hd₁, exitSide, Bool.false_eq_true, ↓reduceIte] at this; dsimp only [qL]; omega)
            hlt hkey'
        · exfalso
          have hneq : st₁.nextHit = st₂.nextHit := ctx.pos_injective hq₁' hq₂' heq
          exact hne (ctx.stepPos_injective hq₁ hq₂ hh (hd₁.trans hd₂.symm) hneq)
        · have hexit : (triangleChart A B C' hd ((ctx.orientedArc q h₂).toFun (ctx.orientedHi st₂))).2 <
              (triangleChart A B C' hd ((ctx.orientedArc q h₁).toFun (ctx.orientedHi st₁))).2 := by
            rw [hf₁, hf₂]
            have e1 : (triangleChart A B C' hd (ctx.pt st₁.nextHit)).2 = ctx.pos qL st₁.nextHit hq₁' := ctx.pos_eq_chart_snd_AC hq₁' B hd
            have e2 : (triangleChart A B C' hd (ctx.pt st₂.nextHit)).2 = ctx.pos qL st₂.nextHit hq₂' := ctx.pos_eq_chart_snd_AC hq₂' B hd
            rw [e1, e2]; exact hgt
          obtain ⟨u, v, hu, hv, huv⟩ := triangle_AB_to_AC_reversed_meet A B C' hd
            (ctx.orientedArc q h₁) (ctx.orientedArc q h₂)
            (ctx.orientedLo st₁) (ctx.orientedHi st₁) (ctx.orientedLo st₂) (ctx.orientedHi st₂)
            hb₁.1 hb₁.2.1 hb₁.2.2 hb₂.1 hb₂.2.1 hb₂.2.2
            (hs₁ ▸ hq₁) (hf₁ ▸ hq₁') (hs₂ ▸ hq₂) (hf₂ ▸ hq₂')
            (hs₁ ▸ ctx.pt_ne_corner h₁ q.i) (hs₁ ▸ ctx.pt_ne_corner h₁ q.j)
            (hf₁ ▸ ctx.pt_ne_corner st₁.nextHit q.i) (hf₁ ▸ ctx.pt_ne_corner st₁.nextHit k)
            (hs₂ ▸ ctx.pt_ne_corner h₂ q.i) (hs₂ ▸ ctx.pt_ne_corner h₂ q.j)
            (hf₂ ▸ ctx.pt_ne_corner st₂.nextHit q.i) (hf₂ ▸ ctx.pt_ne_corner st₂.nextHit k)
            hi₁ hi₂ hord hexit
          exact ctx.crosses_of_oriented_meet q hh hq₁ hq₂ hne hu hv huv
      · -- (false, true): h₁ has head 0, h₂ has head 2, contradicts fwdKey h₂ < fwdKey h₁
        exfalso
        have hlt : ctx.fwdKey q h₁ hq₁ < ctx.fwdKey q h₂ hq₂ := by
          rw [fwdKey, fwdKey, ctx.fwdPath_step hq₁ hh, ctx.fwdPath_step hq₂ hh]
          have hst : ∀ (d₁ d₂ : Bool) x₁ x₂, d₁ = false → d₂ = true →
              (TrajPath.step q (ctx.pos q h₁ hq₁) d₁ x₁).key <
                (TrajPath.step q (ctx.pos q h₂ hq₂) d₂ x₂).key := by
            rintro _ _ x₁ x₂ rfl rfl
            exact TrajKey.cons_lt_of_head_lt (by decide : (0 : Fin 3) < 2) _ _ _ _
          exact hst _ _ _ _ hd₁ hd₂
        exact TrajKey.lt_asymm hlt hk
      · -- (true, false): h₁ exits BC, h₂ exits AC with pos h₁ < pos h₂
        let qR := ctx.rightExitSide q hh ho
        let qL := ctx.leftExitSide q hh ho
        have hq₁' : ctx.onSide qR st₁.nextHit := by
          have := st₁.next_onSide; simpa only [hd₁, exitSide, ↓reduceIte] using this
        have hq₂' : ctx.onSide qL st₂.nextHit := by
          have := st₂.next_onSide; simpa only [hd₂, exitSide, Bool.false_eq_true, ↓reduceIte] using this
        have hfin₁ : ctx.pt st₁.nextHit ∈ closedSegment B C' := by
          rw [closedSegment_symm]; exact hq₁'
        obtain ⟨u, v, hu, hv, huv⟩ := triangle_AB_to_BC_and_AC_meet A B C' hd
          (ctx.orientedArc q h₁) (ctx.orientedArc q h₂)
          (ctx.orientedLo st₁) (ctx.orientedHi st₁) (ctx.orientedLo st₂) (ctx.orientedHi st₂)
          hb₁.2.1 hb₂.2.1
          (hs₁ ▸ hq₁) (hf₁ ▸ hfin₁) (hs₂ ▸ hq₂) (hf₂ ▸ hq₂')
          (hs₁ ▸ ctx.pt_ne_corner h₁ q.i) (hs₁ ▸ ctx.pt_ne_corner h₁ q.j)
          (hf₁ ▸ ctx.pt_ne_corner st₁.nextHit q.j) (hf₁ ▸ ctx.pt_ne_corner st₁.nextHit k)
          (hs₂ ▸ ctx.pt_ne_corner h₂ q.i) (hs₂ ▸ ctx.pt_ne_corner h₂ q.j)
          (hf₂ ▸ ctx.pt_ne_corner st₂.nextHit q.i)
          hi₁ hi₂ hord
        exact ctx.crosses_of_oriented_meet q hh hq₁ hq₂ hne hu hv huv
      · -- (true, true): both exit BC
        let qR := ctx.rightExitSide q hh ho
        have hq₁' : ctx.onSide qR st₁.nextHit := by
          have := st₁.next_onSide; simpa only [hd₁, exitSide, ↓reduceIte] using this
        have hq₂' : ctx.onSide qR st₂.nextHit := by
          have := st₂.next_onSide; simpa only [hd₂, exitSide, ↓reduceIte] using this
        have hkey' : ctx.fwdKey qR st₂.nextHit hq₂' < ctx.fwdKey qR st₁.nextHit hq₁' := by
          have hstep : ∀ (d₁ d₂ : Bool)
              (x₁ : ctx.onSide (ctx.exitSide q hh ho d₁) st₁.nextHit)
              (x₂ : ctx.onSide (ctx.exitSide q hh (ctx.not_outerHoleExit_of_onSide hq₂) d₂) st₂.nextHit),
              d₁ = true → d₂ = true →
              (TrajPath.step q (ctx.pos q h₂ hq₂) d₂ (ctx.fwdPath _ st₂.nextHit x₂)).key <
                (TrajPath.step q (ctx.pos q h₁ hq₁) d₁ (ctx.fwdPath _ st₁.nextHit x₁)).key →
              ctx.fwdKey qR st₂.nextHit hq₂' < ctx.fwdKey qR st₁.nextHit hq₁' := by
            rintro _ _ x₁ x₂ rfl rfl hlt
            simpa only [TrajPath.key, TrajKey.cons_lt_cons_iff, fwdKey, exitSide, ↓reduceIte] using hlt
          exact hstep _ _ _ _ hd₁ hd₂ hk'
        rcases lt_trichotomy (ctx.pos qR st₁.nextHit hq₁') (ctx.pos qR st₂.nextHit hq₂') with hlt | heq | hgt
        · rw [← st₁.next_edge, ← st₂.next_edge]
          exact ih qR st₁.nextHit st₂.nextHit hq₁' hq₂'
            (by have := st₁.next_remSteps; simp only [hd₁, exitSide, ↓reduceIte] at this; dsimp only [qR]; omega)
            hlt hkey'
        · exfalso
          have hneq : st₁.nextHit = st₂.nextHit := ctx.pos_injective hq₁' hq₂' heq
          exact hne (ctx.stepPos_injective hq₁ hq₂ hh (hd₁.trans hd₂.symm) hneq)
        · have hfin₁ : ctx.pt st₁.nextHit ∈ closedSegment B C' := by
            rw [closedSegment_symm]; exact hq₁'
          have hfin₂ : ctx.pt st₂.nextHit ∈ closedSegment B C' := by
            rw [closedSegment_symm]; exact hq₂'
          have hexit : (triangleChart A B C' hd ((ctx.orientedArc q h₁).toFun (ctx.orientedHi st₁))).2 <
              (triangleChart A B C' hd ((ctx.orientedArc q h₂).toFun (ctx.orientedHi st₂))).2 := by
            rw [hf₁, hf₂]
            have e1 : (triangleChart A B C' hd (ctx.pt st₁.nextHit)).2 = 1 - ctx.pos qR st₁.nextHit hq₁' := ctx.one_sub_pos_eq_chart_snd_BC hq₁' A hd
            have e2 : (triangleChart A B C' hd (ctx.pt st₂.nextHit)).2 = 1 - ctx.pos qR st₂.nextHit hq₂' := ctx.one_sub_pos_eq_chart_snd_BC hq₂' A hd
            rw [e1, e2]; linarith
          obtain ⟨u, v, hu, hv, huv⟩ := triangle_AB_to_BC_reversed_meet A B C' hd
            (ctx.orientedArc q h₁) (ctx.orientedArc q h₂)
            (ctx.orientedLo st₁) (ctx.orientedHi st₁) (ctx.orientedLo st₂) (ctx.orientedHi st₂)
            hb₁.1 hb₁.2.1 hb₁.2.2 hb₂.1 hb₂.2.1 hb₂.2.2
            (hs₁ ▸ hq₁) (hf₁ ▸ hfin₁) (hs₂ ▸ hq₂) (hf₂ ▸ hfin₂)
            (hs₁ ▸ ctx.pt_ne_corner h₁ q.i) (hs₁ ▸ ctx.pt_ne_corner h₁ q.j)
            (hf₁ ▸ ctx.pt_ne_corner st₁.nextHit q.j) (hf₁ ▸ ctx.pt_ne_corner st₁.nextHit k)
            (hs₂ ▸ ctx.pt_ne_corner h₂ q.i) (hs₂ ▸ ctx.pt_ne_corner h₂ q.j)
            (hf₂ ▸ ctx.pt_ne_corner st₂.nextHit q.j) (hf₂ ▸ ctx.pt_ne_corner st₂.nextHit k)
            hi₁ hi₂ hord hexit
          exact ctx.crosses_of_oriented_meet q hh hq₁ hq₂ hne hu hv huv

/-! ### Two-order crossing system on each directed mesh side -/

private theorem fwdKey_side_injective (q : ctx.DSide) :
    Function.Injective (fun y : ctx.SideHit q => ctx.fwdKey q y.1 y.2) :=
  fun _ _ h => Subtype.ext (ctx.fwdKey_injective q _ _ h)

private theorem bwdKey_side_injective (q : ctx.DSide) :
    Function.Injective (fun y : ctx.SideHit q =>
      OrderDual.toDual (ctx.fwdKey q.rev y.1 ((ctx.onSide_rev q y.1).mpr y.2))) :=
  fun _ _ h => Subtype.ext (ctx.fwdKey_injective q.rev _ _ (OrderDual.toDual.injective h))

instance instFintypeSideHit (q : ctx.DSide) : Fintype (ctx.SideHit q) := by
  classical
  infer_instance

def sideSystem (q : ctx.DSide) : TwoOrderCrossingSystem ctx.X.val (ctx.SideHit q) where
  leftRank := TwoSidedTrajectorySystem.rankOfKey (fun y : ctx.SideHit q => ctx.fwdKey q y.1 y.2)
  rightRank := TwoSidedTrajectorySystem.rankOfKey (fun y : ctx.SideHit q =>
    OrderDual.toDual (ctx.fwdKey q.rev y.1 ((ctx.onSide_rev q y.1).mpr y.2)))
  leftRank_injective := TwoSidedTrajectorySystem.rankOfKey_injective _ (ctx.fwdKey_side_injective q)
  rightRank_injective := TwoSidedTrajectorySystem.rankOfKey_injective _ (ctx.bwdKey_side_injective q)
  edge x := x.1.1
  order_swap_cross a b hL hR := by
    have hfk : ctx.fwdKey q a.1 a.2 < ctx.fwdKey q b.1 b.2 :=
      (TwoSidedTrajectorySystem.rankOfKey_lt_iff _ (ctx.fwdKey_side_injective q)).mp hL
    have hbk : ctx.fwdKey q.rev a.1 ((ctx.onSide_rev q a.1).mpr a.2) <
        ctx.fwdKey q.rev b.1 ((ctx.onSide_rev q b.1).mpr b.2) := by
      have := (TwoSidedTrajectorySystem.rankOfKey_lt_iff _ (ctx.bwdKey_side_injective q)).mp hR
      exact OrderDual.toDual_lt_toDual.mp this
    rcases lt_trichotomy (ctx.pos q a.1 a.2) (ctx.pos q b.1 b.2) with hlt | heq | hgt
    · have hrev : ctx.pos q.rev b.1 ((ctx.onSide_rev q b.1).mpr b.2) <
          ctx.pos q.rev a.1 ((ctx.onSide_rev q a.1).mpr a.2) := by
        rw [ctx.pos_rev q b.1 b.2, ctx.pos_rev q a.1 a.2]; linarith
      exact ctx.X.val.crosses_symm (ctx.fwdKey_reversal_crosses q.rev _ _ hrev hbk)
    · exfalso
      have hab : a = b := Subtype.ext (ctx.pos_injective a.2 b.2 heq)
      subst hab
      exact TrajKey.lt_irrefl _ hfk
    · exact ctx.X.val.crosses_symm (ctx.fwdKey_reversal_crosses q b.2 a.2 hgt hfk)

theorem sideSystem_edge (q : ctx.DSide) (x : ctx.SideHit q) :
    (ctx.sideSystem q).edge x = x.1.1 := rfl

theorem sideSystem_leftRank_lt_iff (q : ctx.DSide) (a b : ctx.SideHit q) :
    (ctx.sideSystem q).leftRank a < (ctx.sideSystem q).leftRank b ↔
      ctx.fwdKey q a.1 a.2 < ctx.fwdKey q b.1 b.2 :=
  TwoSidedTrajectorySystem.rankOfKey_lt_iff _ (ctx.fwdKey_side_injective q)

theorem sideSystem_rightRank_lt_iff (q : ctx.DSide) (a b : ctx.SideHit q) :
    (ctx.sideSystem q).rightRank a < (ctx.sideSystem q).rightRank b ↔
      ctx.fwdKey q.rev b.1 ((ctx.onSide_rev q b.1).mpr b.2) <
        ctx.fwdKey q.rev a.1 ((ctx.onSide_rev q a.1).mpr a.2) := by
  simp only [sideSystem, TwoSidedTrajectorySystem.rankOfKey_lt_iff _ (ctx.bwdKey_side_injective q),
    OrderDual.toDual_lt_toDual]

end NormalizedMeshCtx

end PSS.Topology
