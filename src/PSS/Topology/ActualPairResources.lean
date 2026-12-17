module

public import PSS.Topology.DirectedTrajectorySystem
public import PSS.Topology.GlobalTraceCharging

@[expose] public section

set_option maxHeartbeats 600000

noncomputable section

namespace PSS.Topology.NormalizedMeshCtx

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
  {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
  (ctx : NormalizedMeshCtx D C F)

/-! ### Pair index encoding and face entry/exit sides -/

def decodePairIdx (idx : Fin 6) : Fin 3 × Bool :=
  (⟨idx.val / 2, by omega⟩, decide (idx.val % 2 = 1))

def encodePairIdx (r : Fin 3) (dir : Bool) : Fin 6 :=
  ⟨2 * r.val + if dir then 1 else 0, by cases dir <;> simp <;> omega⟩

@[simp] theorem decode_encodePairIdx (r : Fin 3) (dir : Bool) :
    decodePairIdx (encodePairIdx r dir) = (r, dir) := by
  fin_cases r <;> cases dir <;> rfl

def faceEntrySide (p : ↥ctx.meshFaces) (r : Fin 3) : ctx.DSide :=
  let hp := (ctx.T.mem_canonicalFaces.mp (ctx.mem_meshFaces.mp p.property).1).1
  let hu := ctx.T.faceRotation_empty hp r
  ⟨(GenericTriangleSystem.faceRotation p.val r).1,
    (GenericTriangleSystem.faceRotation p.val r).2.1,
    (hu.indices_ne ctx.T).1, hu.2.1⟩

theorem faceEntrySide_not_hole (p : ↥ctx.meshFaces) (r : Fin 3) :
    ¬ (ctx.faceEntrySide p r).isInnerHoleEntry ∧ ¬ (ctx.faceEntrySide p r).isOuterHoleExit := by
  have ⟨hcan, hreg⟩ := ctx.mem_meshFaces.mp p.property
  have hp := (ctx.T.mem_canonicalFaces.mp hcan).1
  have hu := ctx.T.faceRotation_empty hp r
  have hop := ctx.T.faceRotation_open hp r
  exact ctx.not_hole_of_emptyFace_sub_meshRegion hu (hop.symm ▸ hreg) (ctx.faceEntrySide p r) rfl rfl

theorem faceEntrySide_leftCorner (p : ↥ctx.meshFaces) (r : Fin 3) :
    ctx.leftCorner (ctx.faceEntrySide p r)
      (ctx.faceEntrySide_not_hole p r).1 (ctx.faceEntrySide_not_hole p r).2 =
      (GenericTriangleSystem.faceRotation p.val r).2.2 := by
  have hp := (ctx.T.mem_canonicalFaces.mp (ctx.mem_meshFaces.mp p.property).1).1
  have hu := ctx.T.faceRotation_empty hp r
  exact (ctx.leftCorner_unique (ctx.faceEntrySide p r)
    (ctx.faceEntrySide_not_hole p r).1 (ctx.faceEntrySide_not_hole p r).2 hu).symm

def faceSideA (p : ↥ctx.meshFaces) (idx : Fin 6) : ctx.DSide :=
  ctx.faceEntrySide p (decodePairIdx idx).1

def faceSideB (p : ↥ctx.meshFaces) (idx : Fin 6) : ctx.DSide :=
  ctx.exitSide (ctx.faceEntrySide p (decodePairIdx idx).1)
    (ctx.faceEntrySide_not_hole p (decodePairIdx idx).1).1
    (ctx.faceEntrySide_not_hole p (decodePairIdx idx).1).2
    (decodePairIdx idx).2

theorem exitSide_rev_not_hole (q : ctx.DSide) (hnh : ¬ q.isInnerHoleEntry)
    (ho : ¬ q.isOuterHoleExit) (dir : Bool) :
    ¬ (ctx.exitSide q hnh ho dir).rev.isInnerHoleEntry ∧
      ¬ (ctx.exitSide q hnh ho dir).rev.isOuterHoleExit := by
  have hf := ctx.leftCorner_emptyFace q hnh ho
  have hreg := ctx.leftCorner_sub_meshRegion q hnh ho
  cases dir
  · simp only [exitSide, Bool.false_eq_true, ↓reduceIte]
    have hf2 := (hf.cyclic ctx.T).cyclic ctx.T
    have hreg2 : openTriangle (ctx.T.corner (ctx.leftCorner q hnh ho))
        (ctx.T.corner q.i) (ctx.T.corner q.j) ⊆ ctx.T.meshRegion := by
      rw [← openTriangle_cyclic_of_pos (hf.cyclic ctx.T).1, ← openTriangle_cyclic_of_pos hf.1]
      exact hreg
    exact ctx.not_hole_of_emptyFace_sub_meshRegion hf2 hreg2 (ctx.leftExitSide q hnh ho).rev rfl rfl
  · simp only [exitSide, ↓reduceIte]
    have hf1 := hf.cyclic ctx.T
    have hreg1 : openTriangle (ctx.T.corner q.j)
        (ctx.T.corner (ctx.leftCorner q hnh ho)) (ctx.T.corner q.i) ⊆ ctx.T.meshRegion := by
      rw [← openTriangle_cyclic_of_pos hf.1]
      exact hreg
    exact ctx.not_hole_of_emptyFace_sub_meshRegion hf1 hreg1 (ctx.rightExitSide q hnh ho).rev rfl rfl

/-! ### Dependent-type congruence helpers -/

theorem fwdKey_congr {q₁ q₂ : ctx.DSide} {h₁ h₂ : ctx.Hit}
    (hq₁ : ctx.onSide q₁ h₁) (hq₂ : ctx.onSide q₂ h₂)
    (hq : q₁ = q₂) (hh : h₁ = h₂) :
    ctx.fwdKey q₁ h₁ hq₁ = ctx.fwdKey q₂ h₂ hq₂ := by
  subst hq hh; rfl

theorem stepPos_dir_congr {q₁ q₂ : ctx.DSide} {h₁ h₂ : ctx.Hit}
    (hq₁ : ctx.onSide q₁ h₁) (hq₂ : ctx.onSide q₂ h₂)
    (hnh₁ : ¬ q₁.isInnerHoleEntry) (hnh₂ : ¬ q₂.isInnerHoleEntry)
    (hq : q₁ = q₂) (hh : h₁ = h₂) :
    (ctx.stepPos q₁ h₁ hq₁ hnh₁).dir = (ctx.stepPos q₂ h₂ hq₂ hnh₂).dir := by
  subst hq hh; rfl

theorem stepPos_nextHit_congr {q₁ q₂ : ctx.DSide} {h₁ h₂ : ctx.Hit}
    (hq₁ : ctx.onSide q₁ h₁) (hq₂ : ctx.onSide q₂ h₂)
    (hnh₁ : ¬ q₁.isInnerHoleEntry) (hnh₂ : ¬ q₂.isInnerHoleEntry)
    (hq : q₁ = q₂) (hh : h₁ = h₂) :
    (ctx.stepPos q₁ h₁ hq₁ hnh₁).nextHit = (ctx.stepPos q₂ h₂ hq₂ hnh₂).nextHit := by
  subst hq hh; rfl

theorem fwdKey_step_eq (q : ctx.DSide) (h : ctx.Hit)
    (hq : ctx.onSide q h) (hnh : ¬ q.isInnerHoleEntry)
    (ho : ¬ q.isOuterHoleExit) (dir : Bool)
    (hdir : (ctx.stepPos q h hq hnh).dir = dir)
    (hq' : ctx.onSide (ctx.exitSide q hnh ho dir) (ctx.stepPos q h hq hnh).nextHit) :
    ctx.fwdKey q h hq =
      let k := ctx.fwdKey (ctx.exitSide q hnh ho dir) (ctx.stepPos q h hq hnh).nextHit hq'
      ⟨(if dir then 2 else 0) :: k.word, k.lastPos⟩ := by
  unfold fwdKey
  rw [ctx.fwdPath_step hq hnh]
  have aux : ∀ (d : Bool) (hd : d = dir) (xp : TrajPath ctx.DSide),
      xp = ctx.fwdPath (ctx.exitSide q hnh ho dir) (ctx.stepPos q h hq hnh).nextHit hq' →
      (TrajPath.step q (ctx.pos q h hq) d xp).key =
        let k := (ctx.fwdPath (ctx.exitSide q hnh ho dir) (ctx.stepPos q h hq hnh).nextHit hq').key
        ⟨(if dir then 2 else 0) :: k.word, k.lastPos⟩ := by
    rintro d rfl _ rfl; cases d <;> rfl
  refine aux _ hdir _ ?_
  have hqc : ∀ (q₁ q₂ : ctx.DSide) (h₁ : ctx.Hit) (x₁ : ctx.onSide q₁ h₁) (x₂ : ctx.onSide q₂ h₁),
      q₁ = q₂ → ctx.fwdPath q₁ h₁ x₁ = ctx.fwdPath q₂ h₁ x₂ := by
    rintro _ _ _ _ _ rfl; rfl
  exact hqc _ _ _ _ _ (by simp only [hdir])

/-! ### Side-exit pair data and PaperPairCondition -/

def directedExitPair (q : ctx.DSide) (hnh : ¬ q.isInnerHoleEntry)
    (ho : ¬ q.isOuterHoleExit) (dir : Bool) :
    SidePairData (ctx.sideSystem q) (ctx.sideSystem (ctx.exitSide q hnh ho dir)) := by
  classical
  let q' := ctx.exitSide q hnh ho dir
  have hq'nh : ¬ q'.rev.isInnerHoleEntry := (ctx.exitSide_rev_not_hole q hnh ho dir).1
  let Fset : Finset (ctx.SideHit q) :=
    Finset.univ.filter (fun x => (ctx.stepPos q x.1 x.2 hnh).dir = dir)
  let Hset : Finset (ctx.SideHit q') :=
    Finset.univ.filter (fun y =>
      (ctx.stepPos q'.rev y.1 ((ctx.onSide_rev q' y.1).mpr y.2) hq'nh).dir = !dir)
  have toFun_mem : ∀ x : {x // x ∈ Fset},
      ∃ (hy : ctx.onSide q' (ctx.stepPos q x.1.1 x.1.2 hnh).nextHit),
        (⟨(ctx.stepPos q x.1.1 x.1.2 hnh).nextHit, hy⟩ : ctx.SideHit q') ∈ Hset := by
    intro x
    have hdir : (ctx.stepPos q x.1.1 x.1.2 hnh).dir = dir := (Finset.mem_filter.mp x.2).2
    have hq_eq : ctx.exitSide q hnh (ctx.not_outerHoleExit_of_onSide x.1.2)
        (ctx.stepPos q x.1.1 x.1.2 hnh).dir = q' := by
      simp only [q', hdir]
    have hy : ctx.onSide q' (ctx.stepPos q x.1.1 x.1.2 hnh).nextHit :=
      hq_eq ▸ (ctx.stepPos q x.1.1 x.1.2 hnh).next_onSide
    refine ⟨hy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hrev := (ctx.stepPos_rev q x.1.1 x.1.2 hnh).1
    have hcon := ctx.stepPos_dir_congr
      ((ctx.onSide_rev q' _).mpr hy)
      ((ctx.onSide_rev _ _).mpr (ctx.stepPos q x.1.1 x.1.2 hnh).next_onSide)
      hq'nh (ctx.stepPos q x.1.1 x.1.2 hnh).next_rev_not_hole
      (congrArg DSide.rev hq_eq.symm) rfl
    rw [hcon, hrev, hdir]
  have invFun_mem : ∀ y : {y // y ∈ Hset},
      ∃ (hx : ctx.onSide q
        (ctx.stepPos q'.rev y.1.1 ((ctx.onSide_rev q' y.1.1).mpr y.1.2) hq'nh).nextHit),
        (⟨(ctx.stepPos q'.rev y.1.1 ((ctx.onSide_rev q' y.1.1).mpr y.1.2) hq'nh).nextHit, hx⟩ :
          ctx.SideHit q) ∈ Fset := by
    intro y
    have hyr := (ctx.onSide_rev q' y.1.1).mpr y.1.2
    have hdir : (ctx.stepPos q'.rev y.1.1 hyr hq'nh).dir = !dir := (Finset.mem_filter.mp y.2).2
    have hret := (ctx.exitSide_rev_leftCorner_and_return q hnh ho dir).1
    have hq_eq : ctx.exitSide q'.rev hq'nh (ctx.not_outerHoleExit_of_onSide hyr)
        (ctx.stepPos q'.rev y.1.1 hyr hq'nh).dir = q.rev := by
      simp only [hdir]; exact hret
    have hx : ctx.onSide q (ctx.stepPos q'.rev y.1.1 hyr hq'nh).nextHit := by
      rw [← ctx.onSide_rev]
      exact hq_eq ▸ (ctx.stepPos q'.rev y.1.1 hyr hq'nh).next_onSide
    refine ⟨hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hrev := (ctx.stepPos_rev q'.rev y.1.1 hyr hq'nh).1
    have hcon := ctx.stepPos_dir_congr hx
      ((ctx.onSide_rev _ _).mpr (ctx.stepPos q'.rev y.1.1 hyr hq'nh).next_onSide)
      hnh (ctx.stepPos q'.rev y.1.1 hyr hq'nh).next_rev_not_hole
      (by rw [hq_eq, DSide.rev_rev]) rfl
    rw [hcon, hrev, hdir, Bool.not_not]
  let eqv : {x // x ∈ Fset} ≃ {y // y ∈ Hset} :=
    { toFun := fun x => ⟨⟨(ctx.stepPos q x.1.1 x.1.2 hnh).nextHit, (toFun_mem x).choose⟩,
        (toFun_mem x).choose_spec⟩
      invFun := fun y => ⟨⟨(ctx.stepPos q'.rev y.1.1 ((ctx.onSide_rev q' y.1.1).mpr y.1.2) hq'nh).nextHit,
        (invFun_mem y).choose⟩, (invFun_mem y).choose_spec⟩
      left_inv := fun x => by
        apply Subtype.ext; apply Subtype.ext
        have hdir : (ctx.stepPos q x.1.1 x.1.2 hnh).dir = dir := (Finset.mem_filter.mp x.2).2
        have hq_eq : q' = ctx.exitSide q hnh (ctx.not_outerHoleExit_of_onSide x.1.2)
            (ctx.stepPos q x.1.1 x.1.2 hnh).dir := by simp only [q', hdir]
        refine Eq.trans ?_ (ctx.stepPos_rev q x.1.1 x.1.2 hnh).2.2
        exact ctx.stepPos_nextHit_congr _ _ hq'nh
          (ctx.stepPos q x.1.1 x.1.2 hnh).next_rev_not_hole
          (congrArg DSide.rev hq_eq) rfl
      right_inv := fun y => by
        apply Subtype.ext; apply Subtype.ext
        have hyr := (ctx.onSide_rev q' y.1.1).mpr y.1.2
        have hdir : (ctx.stepPos q'.rev y.1.1 hyr hq'nh).dir = !dir := (Finset.mem_filter.mp y.2).2
        have hret := (ctx.exitSide_rev_leftCorner_and_return q hnh ho dir).1
        have hq_eq : ctx.exitSide q'.rev hq'nh (ctx.not_outerHoleExit_of_onSide hyr)
            (ctx.stepPos q'.rev y.1.1 hyr hq'nh).dir = q.rev := by
          simp only [hdir]; exact hret
        refine Eq.trans ?_ (ctx.stepPos_rev q'.rev y.1.1 hyr hq'nh).2.2
        exact ctx.stepPos_nextHit_congr _ _ hnh
          (ctx.stepPos q'.rev y.1.1 hyr hq'nh).next_rev_not_hole
          (by rw [hq_eq, DSide.rev_rev]) rfl }
  exact
    { F := Fset
      H := Hset
      equiv := eqv
      left_iff := fun a b => by
        rw [ctx.sideSystem_leftRank_lt_iff, ctx.sideSystem_leftRank_lt_iff]
        have ha : (ctx.stepPos q a.1.1 a.1.2 hnh).dir = dir := (Finset.mem_filter.mp a.2).2
        have hb : (ctx.stepPos q b.1.1 b.1.2 hnh).dir = dir := (Finset.mem_filter.mp b.2).2
        rw [ctx.fwdKey_step_eq q a.1.1 a.1.2 hnh ho dir ha (toFun_mem a).choose,
          ctx.fwdKey_step_eq q b.1.1 b.1.2 hnh ho dir hb (toFun_mem b).choose,
          TrajKey.cons_lt_cons_iff]
        rfl
      right_iff := fun a b => by
        rw [ctx.sideSystem_rightRank_lt_iff, ctx.sideSystem_rightRank_lt_iff]
        have hq'o : ¬ q'.rev.isOuterHoleExit := (ctx.exitSide_rev_not_hole q hnh ho dir).2
        have hret := (ctx.exitSide_rev_leftCorner_and_return q hnh ho dir).1
        have key_step : ∀ x : {x // x ∈ Fset},
            let y := eqv x
            ctx.fwdKey q'.rev y.1.1 ((ctx.onSide_rev q' y.1.1).mpr y.1.2) =
              let k := ctx.fwdKey q.rev x.1.1 ((ctx.onSide_rev q x.1.1).mpr x.1.2)
              ⟨(if !dir then 2 else 0) :: k.word, k.lastPos⟩ := by
          intro x
          let y := eqv x
          have hydir : (ctx.stepPos q'.rev y.1.1 ((ctx.onSide_rev q' y.1.1).mpr y.1.2) hq'nh).dir =
              !dir := (Finset.mem_filter.mp y.2).2
          have hback : (ctx.stepPos q'.rev y.1.1 ((ctx.onSide_rev q' y.1.1).mpr y.1.2) hq'nh).nextHit =
              x.1.1 := congrArg (fun z => z.1.1) (eqv.left_inv x)
          have hon : ctx.onSide (ctx.exitSide q'.rev hq'nh hq'o (!dir))
              (ctx.stepPos q'.rev y.1.1 ((ctx.onSide_rev q' y.1.1).mpr y.1.2) hq'nh).nextHit := by
            rw [hback, hret, ctx.onSide_rev]; exact x.1.2
          change ctx.fwdKey q'.rev y.1.1 _ = _
          rw [ctx.fwdKey_step_eq q'.rev y.1.1 ((ctx.onSide_rev q' y.1.1).mpr y.1.2)
            hq'nh hq'o (!dir) hydir hon]
          have hkc := ctx.fwdKey_congr hon ((ctx.onSide_rev q x.1.1).mpr x.1.2) hret hback
          dsimp only
          rw [hkc]
        rw [key_step a, key_step b, TrajKey.cons_lt_cons_iff]
      edge_eq := fun a => (ctx.stepPos q a.1.1 a.1.2 hnh).next_edge.symm }

theorem directedExitPair_paperPairCondition (q : ctx.DSide) (hnh : ¬ q.isInnerHoleEntry)
    (ho : ¬ q.isOuterHoleExit) (dir : Bool) :
    (ctx.directedExitPair q hnh ho dir).PaperPairCondition := by
  classical
  let q' := ctx.exitSide q hnh ho dir
  have hq'nh : ¬ q'.rev.isInnerHoleEntry := (ctx.exitSide_rev_not_hole q hnh ho dir).1
  have hq'o : ¬ q'.rev.isOuterHoleExit := (ctx.exitSide_rev_not_hole q hnh ho dir).2
  have head_lt : ∀ (s : ctx.DSide) (hs : ¬ s.isInnerHoleEntry) (x y : ctx.SideHit s),
      (ctx.stepPos s x.1 x.2 hs).dir = false →
      (ctx.stepPos s y.1 y.2 hs).dir = true →
      ctx.fwdKey s x.1 x.2 < ctx.fwdKey s y.1 y.2 := by
    intro s hs x y hdx hdy
    have hxo := ctx.not_outerHoleExit_of_onSide x.2
    rw [ctx.fwdKey_step_eq s x.1 x.2 hs hxo false hdx (by simpa [hdx] using (ctx.stepPos s x.1 x.2 hs).next_onSide),
      ctx.fwdKey_step_eq s y.1 y.2 hs hxo true hdy (by simpa [hdy] using (ctx.stepPos s y.1 y.2 hs).next_onSide)]
    exact TrajKey.cons_lt_of_head_lt (by decide : (0 : Fin 3) < 2) _ _ _ _
  cases dir
  · left
    refine ⟨?_, ?_⟩
    · intro x hx y hlt
      have hdx : (ctx.stepPos q x.1 x.2 hnh).dir = false := by
        simpa [directedExitPair] using hx
      have hkl := (ctx.sideSystem_leftRank_lt_iff q y x).mp hlt
      suffices (ctx.stepPos q y.1 y.2 hnh).dir = false by
        simpa [directedExitPair] using this
      cases hdy : (ctx.stepPos q y.1 y.2 hnh).dir
      · rfl
      · exact absurd hkl (TrajKey.lt_asymm (head_lt q hnh x y hdx hdy))
    · intro x hx y hlt
      have hdx : (ctx.stepPos q'.rev x.1 ((ctx.onSide_rev q' x.1).mpr x.2) hq'nh).dir = true := by
        simpa [directedExitPair, q'] using hx
      have hkr := (ctx.sideSystem_rightRank_lt_iff q' y x).mp hlt
      suffices (ctx.stepPos q'.rev y.1 ((ctx.onSide_rev q' y.1).mpr y.2) hq'nh).dir = true by
        simpa [directedExitPair, q'] using this
      cases hdy : (ctx.stepPos q'.rev y.1 ((ctx.onSide_rev q' y.1).mpr y.2) hq'nh).dir
      · exact absurd hkr (TrajKey.lt_asymm
          (head_lt q'.rev hq'nh ⟨y.1, (ctx.onSide_rev q' y.1).mpr y.2⟩
            ⟨x.1, (ctx.onSide_rev q' x.1).mpr x.2⟩ hdy hdx))
      · rfl
  · right
    refine ⟨?_, ?_⟩
    · intro x hx y hlt
      have hdx : (ctx.stepPos q x.1 x.2 hnh).dir = true := by
        simpa [directedExitPair] using hx
      have hkl := (ctx.sideSystem_leftRank_lt_iff q x y).mp hlt
      suffices (ctx.stepPos q y.1 y.2 hnh).dir = true by
        simpa [directedExitPair] using this
      cases hdy : (ctx.stepPos q y.1 y.2 hnh).dir
      · exact absurd hkl (TrajKey.lt_asymm (head_lt q hnh y x hdy hdx))
      · rfl
    · intro x hx y hny
      have hdx : (ctx.stepPos q'.rev x.1 ((ctx.onSide_rev q' x.1).mpr x.2) hq'nh).dir = false := by
        simpa [directedExitPair, q'] using hx
      have hdy : (ctx.stepPos q'.rev y.1 ((ctx.onSide_rev q' y.1).mpr y.2) hq'nh).dir = true := by
        have hne : (ctx.stepPos q'.rev y.1 ((ctx.onSide_rev q' y.1).mpr y.2) hq'nh).dir ≠ false := by
          simpa [directedExitPair, q'] using hny
        cases hd : (ctx.stepPos q'.rev y.1 ((ctx.onSide_rev q' y.1).mpr y.2) hq'nh).dir <;>
          simp_all
      exact (ctx.sideSystem_rightRank_lt_iff q' y x).mpr
        (head_lt q'.rev hq'nh ⟨x.1, (ctx.onSide_rev q' x.1).mpr x.2⟩
          ⟨y.1, (ctx.onSide_rev q' y.1).mpr y.2⟩ hdx hdy)

/-! ### Assembled global `PairResources` and switch extraction -/

def actualPairResources :
    PairResources ctx.X.val ctx.DSide ↥ctx.meshFaces (fun q => ctx.SideHit q) where
  system := ctx.sideSystem
  sideA := ctx.faceSideA
  sideB := ctx.faceSideB
  pair p idx := ctx.directedExitPair
    (ctx.faceEntrySide p (decodePairIdx idx).1)
    (ctx.faceEntrySide_not_hole p (decodePairIdx idx).1).1
    (ctx.faceEntrySide_not_hole p (decodePairIdx idx).1).2
    (decodePairIdx idx).2
  pair_condition p idx := ctx.directedExitPair_paperPairCondition
    (ctx.faceEntrySide p (decodePairIdx idx).1)
    (ctx.faceEntrySide_not_hole p (decodePairIdx idx).1).1
    (ctx.faceEntrySide_not_hole p (decodePairIdx idx).1).2
    (decodePairIdx idx).2

theorem directedExitPair_switch_of_step
    (q : ctx.DSide) (hnh : ¬ q.isInnerHoleEntry) (ho : ¬ q.isOuterHoleExit) (dir : Bool)
    (h : ctx.Hit) (hq : ctx.onSide q h)
    (hdir : (ctx.stepPos q h hq hnh).dir = dir)
    (hq' : ctx.onSide (ctx.exitSide q hnh ho dir) (ctx.stepPos q h hq hnh).nextHit)
    (b₁ b₂ : Edge G) (hne : b₁ ≠ b₂)
    (hb₁ : SuccessorCurve (ctx.sideSystem q) ⟨h, hq⟩ b₁)
    (hb₂ : SuccessorCurve (ctx.sideSystem (ctx.exitSide q hnh ho dir))
      ⟨(ctx.stepPos q h hq hnh).nextHit, hq'⟩ b₂) :
    ∃ x : {x // x ∈ (ctx.directedExitPair q hnh ho dir).F},
      (ctx.directedExitPair q hnh ho dir).Switch x ∧ x.1.1 = h := by
  classical
  have hxF : (⟨h, hq⟩ : ctx.SideHit q) ∈ (ctx.directedExitPair q hnh ho dir).F := by
    simp [directedExitPair, hdir]
  refine ⟨⟨⟨h, hq⟩, hxF⟩, ⟨b₁, ?_⟩, rfl⟩
  intro hiff
  have hb₁' : SuccessorCurve (ctx.sideSystem (ctx.exitSide q hnh ho dir))
      ⟨(ctx.stepPos q h hq hnh).nextHit, hq'⟩ b₁ := by
    have := hiff.mp hb₁
    exact this
  exact hne (successorCurve_unique _ _ hb₁' hb₂)

theorem exists_triangleWitness_of_step_switch
    (q : ctx.DSide) (h : ctx.Hit) (hq : ctx.onSide q h) (hnh : ¬ q.isInnerHoleEntry)
    (b₁ b₂ : Edge G) (hne : b₁ ≠ b₂)
    (hb₁ : SuccessorCurve (ctx.sideSystem q) ⟨h, hq⟩ b₁)
    (hb₂ : SuccessorCurve
      (ctx.sideSystem (ctx.exitSide q hnh (ctx.not_outerHoleExit_of_onSide hq)
        (ctx.stepPos q h hq hnh).dir))
      ⟨(ctx.stepPos q h hq hnh).nextHit, (ctx.stepPos q h hq hnh).next_onSide⟩ b₂) :
    ∃ w : Σ t : ↥ctx.meshFaces, ctx.actualPairResources.TriangleWitness t,
      ctx.actualPairResources.project (.inr w) = h.1 := by
  let ho := ctx.not_outerHoleExit_of_onSide hq
  let dir := (ctx.stepPos q h hq hnh).dir
  obtain ⟨p, r, hrot⟩ := ctx.exists_canonical_meshFace
    (ctx.leftCorner_emptyFace q hnh ho) (ctx.leftCorner_sub_meshRegion q hnh ho)
  let idx := encodePairIdx r dir
  have hdec : decodePairIdx idx = (r, dir) := decode_encodePairIdx r dir
  have hqA : ctx.faceEntrySide p (decodePairIdx idx).1 = q := by
    rw [hdec]
    exact DSide.ext (by simp [faceEntrySide, hrot]) (by simp [faceEntrySide, hrot])
  have hqA_dir : (decodePairIdx idx).2 = dir := by rw [hdec]
  have hsw : ∀ (qA : ctx.DSide) (hnhA : ¬ qA.isInnerHoleEntry) (hoA : ¬ qA.isOuterHoleExit)
      (dA : Bool), qA = q → dA = dir →
      ∃ x : {x // x ∈ (ctx.directedExitPair qA hnhA hoA dA).F},
        (ctx.directedExitPair qA hnhA hoA dA).Switch x ∧ x.1.1 = h := by
    rintro qA _ _ dA rfl rfl
    exact ctx.directedExitPair_switch_of_step qA hnh ho dir h hq rfl
      (ctx.stepPos qA h hq hnh).next_onSide b₁ b₂ hne hb₁ hb₂
  obtain ⟨x, hxsw, hxeq⟩ := hsw _ _ _ _ hqA hqA_dir
  exact ⟨⟨p, ⟨idx, ⟨x, hxsw⟩⟩⟩, congrArg Sigma.fst hxeq⟩

end PSS.Topology.NormalizedMeshCtx
