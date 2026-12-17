module

public import PSS.Topology.DirectedMeshGeometry
public import PSS.Topology.TriangleDivergenceAll

@[expose] public section

set_option maxHeartbeats 600000

noncomputable section

namespace PSS.Topology.NormalizedMeshCtx

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
  {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
  (ctx : NormalizedMeshCtx D C F)

/-! ### Transversality and crossing orientation along directed mesh sides -/

def CrossesPos (q : ctx.DSide) (h : ctx.Hit) : Prop :=
  ∃ ε > 0,
    (∀ u ∈ Set.Ioo ((ctx.W h.1).param h.2 - ε) ((ctx.W h.1).param h.2),
      triangleDet (ctx.T.corner q.i) (ctx.T.corner q.j) ((ctx.X.val.curve h.1).toFun u) < 0) ∧
    (∀ u ∈ Set.Ioo ((ctx.W h.1).param h.2) ((ctx.W h.1).param h.2 + ε),
      0 < triangleDet (ctx.T.corner q.i) (ctx.T.corner q.j) ((ctx.X.val.curve h.1).toFun u))

def CrossesNeg (q : ctx.DSide) (h : ctx.Hit) : Prop :=
  ∃ ε > 0,
    (∀ u ∈ Set.Ioo ((ctx.W h.1).param h.2 - ε) ((ctx.W h.1).param h.2),
      0 < triangleDet (ctx.T.corner q.i) (ctx.T.corner q.j) ((ctx.X.val.curve h.1).toFun u)) ∧
    (∀ u ∈ Set.Ioo ((ctx.W h.1).param h.2) ((ctx.W h.1).param h.2 + ε),
      triangleDet (ctx.T.corner q.i) (ctx.T.corner q.j) ((ctx.X.val.curve h.1).toFun u) < 0)

theorem det_transverse_at_hit {q : ctx.DSide} {h : ctx.Hit} (hq : ctx.onSide q h) :
    ctx.CrossesPos q h ∨ ctx.CrossesNeg q h := by
  obtain ⟨k, hik, hjk⟩ := GenericTriangleSystem.exists_third_corner q.i q.j q.ne
  have hdet_ne : triangleDet (ctx.T.corner q.i) (ctx.T.corner q.j) (ctx.T.corner k) ≠ 0 :=
    ctx.T.triples_generic q.i q.j k q.ne hjk hik
  let φ := triangleChart (ctx.T.corner q.i) (ctx.T.corner q.j) (ctx.T.corner k) hdet_ne
  let t := (ctx.W h.1).param h.2
  have hhit := (ctx.W h.1).hit h.2
  obtain ⟨ε, hε, hgerm⟩ := ctx.hg h.1 t hhit
  have hptD : (D.curve h.1).toFun t = ctx.pt h :=
    (hgerm t ⟨by linarith, by linarith⟩).symm
  have hbase : φ ((D.curve h.1).toFun t) ∈ horizontalBase 0 1 := by
    rw [← triangleChart_base (ctx.T.corner q.i) (ctx.T.corner q.j) (ctx.T.corner k) hdet_ne]
    exact ⟨ctx.pt h, hq, by rw [hptD]⟩
  have htrD := ctx.T.candidate_segment_transverse ctx.hF q.i q.j k q.ne hjk hik h.1 t hhit.1 hbase
  have htrX : ((ctx.X.val.mapPlane φ).curve h.1).TransverseAt t :=
    Arc.transverseAt_of_local_eq ((D.mapPlane φ).curve h.1) ((ctx.X.val.mapPlane φ).curve h.1) t ε hε (fun s hs => congrArg φ (hgerm s hs)) htrD
  obtain ⟨δ, hδ, hcase⟩ := htrX
  have hcoord : ∀ s, (((ctx.X.val.mapPlane φ).curve h.1).toFun s).2 =
      triangleDet (ctx.T.corner q.i) (ctx.T.corner q.j) ((ctx.X.val.curve h.1).toFun s) /
        triangleDet (ctx.T.corner q.i) (ctx.T.corner q.j) (ctx.T.corner k) := fun s =>
    (triangleDet_chart_coordinates _ _ _ _ hdet_ne).2.1
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · rcases hcase with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · right
      refine ⟨δ, hδ, fun u hu => ?_, fun u hu => ?_⟩
      · have h1 := hcoord u ▸ hL u hu
        exact ((div_neg_iff.mp h1).resolve_right (fun h => by linarith [h.2])).1
      · have h1 := hcoord u ▸ hR u hu
        exact ((div_pos_iff.mp h1).resolve_left (fun h => by linarith [h.2])).1
    · left
      refine ⟨δ, hδ, fun u hu => ?_, fun u hu => ?_⟩
      · have h1 := hcoord u ▸ hL u hu
        exact ((div_pos_iff.mp h1).resolve_left (fun h => by linarith [h.2])).1
      · have h1 := hcoord u ▸ hR u hu
        exact ((div_neg_iff.mp h1).resolve_right (fun h => by linarith [h.2])).1
  · rcases hcase with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · left
      refine ⟨δ, hδ, fun u hu => ?_, fun u hu => ?_⟩
      · have h1 := hcoord u ▸ hL u hu
        exact ((div_neg_iff.mp h1).resolve_left (fun h => by linarith [h.2])).1
      · have h1 := hcoord u ▸ hR u hu
        exact ((div_pos_iff.mp h1).resolve_right (fun h => by linarith [h.2])).1
    · right
      refine ⟨δ, hδ, fun u hu => ?_, fun u hu => ?_⟩
      · have h1 := hcoord u ▸ hL u hu
        exact ((div_pos_iff.mp h1).resolve_right (fun h => by linarith [h.2])).1
      · have h1 := hcoord u ▸ hR u hu
        exact ((div_neg_iff.mp h1).resolve_left (fun h => by linarith [h.2])).1

theorem not_crossesPos_and_crossesNeg (q : ctx.DSide) (h : ctx.Hit) :
    ¬ (ctx.CrossesPos q h ∧ ctx.CrossesNeg q h) := by
  rintro ⟨⟨ε₁, hε₁, -, hR₁⟩, ⟨ε₂, hε₂, -, hR₂⟩⟩
  set u := (ctx.W h.1).param h.2 + min ε₁ ε₂ / 2
  have hm : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have h1 := hR₁ u ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith [min_le_left ε₁ ε₂]⟩
  have h2 := hR₂ u ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith [min_le_right ε₁ ε₂]⟩
  linarith

theorem crossesPos_rev_iff (q : ctx.DSide) (h : ctx.Hit) :
    ctx.CrossesPos q.rev h ↔ ctx.CrossesNeg q h := by
  unfold CrossesPos CrossesNeg
  change (∃ ε > 0,
    (∀ u ∈ Set.Ioo _ _, triangleDet (ctx.T.corner q.j) (ctx.T.corner q.i) _ < 0) ∧
    (∀ u ∈ Set.Ioo _ _, 0 < triangleDet (ctx.T.corner q.j) (ctx.T.corner q.i) _)) ↔ _
  simp only [triangleDet_swap (ctx.T.corner q.j) (ctx.T.corner q.i), neg_lt_zero, neg_pos]

theorem crossesNeg_rev_iff (q : ctx.DSide) (h : ctx.Hit) :
    ctx.CrossesNeg q.rev h ↔ ctx.CrossesPos q h := by
  unfold CrossesPos CrossesNeg
  change (∃ ε > 0,
    (∀ u ∈ Set.Ioo _ _, 0 < triangleDet (ctx.T.corner q.j) (ctx.T.corner q.i) _) ∧
    (∀ u ∈ Set.Ioo _ _, triangleDet (ctx.T.corner q.j) (ctx.T.corner q.i) _ < 0)) ↔ _
  simp only [triangleDet_swap (ctx.T.corner q.j) (ctx.T.corner q.i), neg_lt_zero, neg_pos]

def goingFwd (q : ctx.DSide) (h : ctx.Hit) : Bool := by
  classical exact decide (ctx.CrossesPos q h)

theorem goingFwd_eq_true_iff (q : ctx.DSide) (h : ctx.Hit) :
    ctx.goingFwd q h = true ↔ ctx.CrossesPos q h := by
  classical simp [goingFwd]

theorem goingFwd_eq_false_iff {q : ctx.DSide} {h : ctx.Hit} (hq : ctx.onSide q h) :
    ctx.goingFwd q h = false ↔ ctx.CrossesNeg q h := by
  classical
  simp only [goingFwd, decide_eq_false_iff_not]
  constructor
  · intro hnp
    exact (ctx.det_transverse_at_hit hq).resolve_left hnp
  · intro hn hp
    exact ctx.not_crossesPos_and_crossesNeg q h ⟨hp, hn⟩

theorem goingFwd_rev {q : ctx.DSide} {h : ctx.Hit} (hq : ctx.onSide q h) :
    ctx.goingFwd q.rev h = !(ctx.goingFwd q h) := by
  have hqr := (ctx.onSide_rev q h).mpr hq
  cases hf : ctx.goingFwd q h
  · simp only [Bool.not_false, ctx.goingFwd_eq_true_iff, ctx.crossesPos_rev_iff]
    exact (ctx.goingFwd_eq_false_iff hq).mp hf
  · simp only [Bool.not_true, ctx.goingFwd_eq_false_iff hqr, ctx.crossesNeg_rev_iff]
    exact (ctx.goingFwd_eq_true_iff q h).mp hf

/-! ### Endpoint orientation on vertex-hole boundaries -/

theorem det_pos_of_mem_holeOpen {v : V} (r : Fin 3) {z : Point}
    (hz : z ∈ ctx.T.triangleOpen (some v)) :
    0 < triangleDet (ctx.T.corner (some v, r)) (ctx.T.corner (some v, r + 1)) z := by
  have ⟨h01, h12, h20⟩ := triangle_positive_dets_of_mem _ _ _ z (ctx.T.positive (some v)) hz
  fin_cases r
  · exact h01
  · exact h12
  · exact h20

theorem goingFwd_of_innerHole_zero {q : ctx.DSide} {e : Edge G}
    (hq : ctx.onSide q ⟨e, 0⟩) (hh : q.isInnerHoleEntry) :
    ctx.goingFwd q ⟨e, 0⟩ = false := by
  rw [ctx.goingFwd_eq_false_iff hq]
  rcases hh with ⟨v, r, hi, hj⟩
  have hmem : ctx.pt ⟨e, 0⟩ ∈ ctx.T.boundarySide (some v, r) := by
    simpa only [onSide, DSide.seg, hi, hj, GenericTriangleSystem.boundarySide] using hq
  have hv : v = e.source := by
    rcases ctx.onSide_innerHole_endpoint hmem with ⟨hv, -⟩ | ⟨-, hL⟩
    · exact hv
    · have := congrArg Fin.val hL; simp at this
  subst hv
  obtain ⟨s, -, hs, -, -, -, -, hsu, -, hpre, -, -, -⟩ :=
    ctx.T.normalized_endpoint_phases ctx.M ctx.hB ctx.hsub ctx.hv ctx.hg ctx.hF e
  have hs_eq : (ctx.W e).param 0 = s :=
    hsu _ (Set.Ioo_subset_Icc_self ((ctx.W e).hit 0).1) (ctx.W e).source_boundary
  refine (ctx.det_transverse_at_hit hq).resolve_left ?_
  rintro ⟨ε, hε, hL, -⟩
  let u := s - min s ε / 2
  have hm : 0 < min s ε := lt_min hs hε
  have huL : u ∈ Set.Ioo ((ctx.W e).param 0 - ε) ((ctx.W e).param 0) :=
    ⟨by dsimp only [u]; linarith [min_le_right s ε], by dsimp only [u]; linarith⟩
  have hu0 : u ∈ Set.Ico (0 : ℝ) s :=
    ⟨by dsimp only [u]; linarith [min_le_left s ε], by dsimp only [u]; linarith⟩
  have hpos := ctx.det_pos_of_mem_holeOpen r (hpre u hu0)
  have hneg := hL u huL
  rw [hi, hj] at hneg
  linarith

theorem goingFwd_of_innerHole_last {q : ctx.DSide} {e : Edge G}
    (hq : ctx.onSide q ⟨e, Fin.last ((ctx.W e).m + 1)⟩) (hh : q.isInnerHoleEntry) :
    ctx.goingFwd q ⟨e, Fin.last ((ctx.W e).m + 1)⟩ = true := by
  rw [ctx.goingFwd_eq_true_iff]
  rcases hh with ⟨v, r, hi, hj⟩
  have hmem : ctx.pt ⟨e, Fin.last ((ctx.W e).m + 1)⟩ ∈ ctx.T.boundarySide (some v, r) := by
    simpa only [onSide, DSide.seg, hi, hj, GenericTriangleSystem.boundarySide] using hq
  have hv : v = e.target := by
    rcases ctx.onSide_innerHole_endpoint hmem with ⟨-, h0⟩ | ⟨hv, -⟩
    · have := congrArg Fin.val h0; simp at this
    · exact hv
  subst hv
  obtain ⟨-, t, -, -, ht, -, -, -, htu, -, hpost, -, -⟩ :=
    ctx.T.normalized_endpoint_phases ctx.M ctx.hB ctx.hsub ctx.hv ctx.hg ctx.hF e
  have ht_eq : (ctx.W e).param (Fin.last ((ctx.W e).m + 1)) = t :=
    htu _ (Set.Ioo_subset_Icc_self ((ctx.W e).hit (Fin.last _)).1) (ctx.W e).target_boundary
  refine (ctx.det_transverse_at_hit hq).resolve_right ?_
  rintro ⟨ε, hε, -, hR⟩
  let u := t + min (1 - t) ε / 2
  have hm : 0 < min (1 - t) ε := lt_min (by linarith) hε
  have huR : u ∈ Set.Ioo ((ctx.W e).param (Fin.last ((ctx.W e).m + 1)))
      ((ctx.W e).param (Fin.last ((ctx.W e).m + 1)) + ε) :=
    ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith [min_le_right (1 - t) ε]⟩
  have hu1 : u ∈ Set.Ioc t 1 :=
    ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith [min_le_left (1 - t) ε]⟩
  have hpos := ctx.det_pos_of_mem_holeOpen r (hpost u hu1)
  have hneg := hR u huR
  rw [hi, hj] at hneg
  linarith

theorem idx_zero_rev_innerHole_and_fwd {q : ctx.DSide} {e : Edge G}
    (hq : ctx.onSide q ⟨e, 0⟩) (hnh : ¬ q.isInnerHoleEntry) :
    q.rev.isInnerHoleEntry ∧ ctx.goingFwd q ⟨e, 0⟩ = true := by
  obtain ⟨r, hr⟩ := ctx.exists_boundarySide_of_source e
  let q₀ : ctx.DSide := ⟨(some e.source, r), (some e.source, r + 1),
    by intro he; have := congrArg Prod.snd he; fin_cases r <;> simp at this,
    ctx.hB ⟨(some e.source, r), rfl⟩⟩
  have hrev : q.rev.isInnerHoleEntry := by
    rcases ctx.onSide_unique_dSide hq hr (q₂ := q₀) with rfl | rfl
    · exact absurd ⟨e.source, r, rfl, rfl⟩ hnh
    · exact ⟨e.source, r, rfl, rfl⟩
  refine ⟨hrev, ?_⟩
  have hf := ctx.goingFwd_of_innerHole_zero ((ctx.onSide_rev q _).mpr hq) hrev
  rw [ctx.goingFwd_rev hq] at hf
  cases hb : ctx.goingFwd q ⟨e, 0⟩ <;> simp_all

theorem idx_last_rev_innerHole_and_bwd {q : ctx.DSide} {e : Edge G}
    (hq : ctx.onSide q ⟨e, Fin.last ((ctx.W e).m + 1)⟩) (hnh : ¬ q.isInnerHoleEntry) :
    q.rev.isInnerHoleEntry ∧ ctx.goingFwd q ⟨e, Fin.last ((ctx.W e).m + 1)⟩ = false := by
  obtain ⟨r, hr⟩ := ctx.exists_boundarySide_of_target e
  let q₀ : ctx.DSide := ⟨(some e.target, r), (some e.target, r + 1),
    by intro he; have := congrArg Prod.snd he; fin_cases r <;> simp at this,
    ctx.hB ⟨(some e.target, r), rfl⟩⟩
  have hrev : q.rev.isInnerHoleEntry := by
    rcases ctx.onSide_unique_dSide hq hr (q₂ := q₀) with rfl | rfl
    · exact absurd ⟨e.target, r, rfl, rfl⟩ hnh
    · exact ⟨e.target, r, rfl, rfl⟩
  refine ⟨hrev, ?_⟩
  have hf := ctx.goingFwd_of_innerHole_last ((ctx.onSide_rev q _).mpr hq) hrev
  rw [ctx.goingFwd_rev hq] at hf
  cases hb : ctx.goingFwd q ⟨e, Fin.last ((ctx.W e).m + 1)⟩ <;> simp_all

theorem not_innerHole_of_fwd_lt_last {q : ctx.DSide} {h : ctx.Hit}
    (hq : ctx.onSide q h) (hfwd : ctx.goingFwd q h = true)
    (hlt : h.2.val < (ctx.W h.1).m + 1) : ¬ q.isInnerHoleEntry := by
  rintro ⟨v, r, hi, hj⟩
  rcases h with ⟨e, idx⟩
  have hmem : ctx.pt ⟨e, idx⟩ ∈ ctx.T.boundarySide (some v, r) := by
    simpa only [onSide, DSide.seg, hi, hj, GenericTriangleSystem.boundarySide] using hq
  rcases ctx.onSide_innerHole_endpoint hmem with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · have := ctx.goingFwd_of_innerHole_zero hq ⟨v, r, hi, hj⟩
    simp_all
  · simp at hlt

theorem not_innerHole_of_bwd_pos {q : ctx.DSide} {h : ctx.Hit}
    (hq : ctx.onSide q h) (hbwd : ctx.goingFwd q h = false)
    (hpos : 0 < h.2.val) : ¬ q.isInnerHoleEntry := by
  rintro ⟨v, r, hi, hj⟩
  rcases h with ⟨e, idx⟩
  have hmem : ctx.pt ⟨e, idx⟩ ∈ ctx.T.boundarySide (some v, r) := by
    simpa only [onSide, DSide.seg, hi, hj, GenericTriangleSystem.boundarySide] using hq
  rcases ctx.onSide_innerHole_endpoint hmem with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · simp at hpos
  · have := ctx.goingFwd_of_innerHole_last hq ⟨v, r, hi, hj⟩
    simp_all

theorem fwd_lt_last_of_not_innerHole {q : ctx.DSide} {h : ctx.Hit}
    (hq : ctx.onSide q h) (hnh : ¬ q.isInnerHoleEntry)
    (hfwd : ctx.goingFwd q h = true) : h.2.val < (ctx.W h.1).m + 1 := by
  by_contra hge
  have hlt' := h.2.isLt
  have heq : h.2 = Fin.last ((ctx.W h.1).m + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
  rcases h with ⟨e, idx⟩
  dsimp only at heq hfwd hq
  rw [heq] at hfwd hq
  have := (ctx.idx_last_rev_innerHole_and_bwd hq hnh).2
  simp_all

theorem bwd_pos_of_not_innerHole {q : ctx.DSide} {h : ctx.Hit}
    (hq : ctx.onSide q h) (hnh : ¬ q.isInnerHoleEntry)
    (hbwd : ctx.goingFwd q h = false) : 0 < h.2.val := by
  by_contra hle
  have heq : h.2 = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
  rcases h with ⟨e, idx⟩
  dsimp only at heq hbwd hq
  rw [heq] at hbwd hq
  have := (ctx.idx_zero_rev_innerHole_and_fwd hq hnh).2
  simp_all

def remSteps (q : ctx.DSide) (h : ctx.Hit) : ℕ :=
  if ctx.goingFwd q h = true then (ctx.W h.1).m + 1 - h.2.val else h.2.val

/-! ### Exit sides and single-triangle traversal step -/

def leftExitSide (q : ctx.DSide) (hnh : ¬ q.isInnerHoleEntry)
    (ho : ¬ q.isOuterHoleExit) : ctx.DSide where
  i := q.i
  j := ctx.leftCorner q hnh ho
  ne := (ctx.leftCorner_emptyFace q hnh ho |>.indices_ne ctx.T).2.2
  mem := (ctx.leftCorner_emptyFace q hnh ho).2.2.1

def rightExitSide (q : ctx.DSide) (hnh : ¬ q.isInnerHoleEntry)
    (ho : ¬ q.isOuterHoleExit) : ctx.DSide where
  i := ctx.leftCorner q hnh ho
  j := q.j
  ne := (ctx.leftCorner_emptyFace q hnh ho |>.indices_ne ctx.T).2.1.symm
  mem := by rw [closedSegment_symm]; exact (ctx.leftCorner_emptyFace q hnh ho).2.2.2.1

def exitSide (q : ctx.DSide) (hnh : ¬ q.isInnerHoleEntry)
    (ho : ¬ q.isOuterHoleExit) (dir : Bool) : ctx.DSide :=
  if dir then ctx.rightExitSide q hnh ho else ctx.leftExitSide q hnh ho

theorem exitSide_rev_not_hole_aux (q : ctx.DSide) (hnh : ¬ q.isInnerHoleEntry)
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

structure StepResult (q : ctx.DSide) (h : ctx.Hit)
    (hnh : ¬ q.isInnerHoleEntry) (ho : ¬ q.isOuterHoleExit) where
  dir : Bool
  nextHit : ctx.Hit
  next_edge : nextHit.1 = h.1
  next_onSide : ctx.onSide (ctx.exitSide q hnh ho dir) nextHit
  next_goingFwd : ctx.goingFwd (ctx.exitSide q hnh ho dir) nextHit = ctx.goingFwd q h
  next_remSteps : ctx.remSteps (ctx.exitSide q hnh ho dir) nextHit + 1 = ctx.remSteps q h
  next_idx_of_fwd : ctx.goingFwd q h = true → nextHit.2.val = h.2.val + 1
  next_idx_of_bwd : ctx.goingFwd q h = false → nextHit.2.val + 1 = h.2.val
  next_rev_not_hole : ¬ (ctx.exitSide q hnh ho dir).rev.isInnerHoleEntry
  gapIdx : Fin ((ctx.W h.1).m + 1)
  gap_endpoints_of_fwd : ctx.goingFwd q h = true → h.2 = gapIdx.castSucc ∧ nextHit = ⟨h.1, gapIdx.succ⟩
  gap_endpoints_of_bwd : ctx.goingFwd q h = false → h.2 = gapIdx.succ ∧ nextHit = ⟨h.1, gapIdx.castSucc⟩
  gap_inside : ∀ u ∈ Set.Ioo ((ctx.W h.1).param gapIdx.castSucc) ((ctx.W h.1).param gapIdx.succ),
    (ctx.X.val.curve h.1).toFun u ∈
      openTriangle (ctx.T.corner q.i) (ctx.T.corner q.j) (ctx.T.corner (ctx.leftCorner q hnh ho))

theorem gap_face_in_leftTriangle
    (q : ctx.DSide) (hnh : ¬ q.isInnerHoleEntry) (ho : ¬ q.isOuterHoleExit)
    (e : Edge G) (g : Fin ((ctx.W e).m + 1)) (i₀ i₁ : Fin ((ctx.W e).m + 2))
    (hend : (i₀ = g.castSucc ∧ i₁ = g.succ) ∨ (i₀ = g.succ ∧ i₁ = g.castSucc))
    (hq₀ : ctx.onSide q ⟨e, i₀⟩)
    (hpos : ∃ u ∈ Set.Ioo ((ctx.W e).param g.castSucc) ((ctx.W e).param g.succ),
      0 < triangleDet (ctx.T.corner q.i) (ctx.T.corner q.j) ((ctx.X.val.curve e).toFun u)) :
    (∀ u ∈ Set.Ioo ((ctx.W e).param g.castSucc) ((ctx.W e).param g.succ),
      (ctx.X.val.curve e).toFun u ∈
        openTriangle (ctx.T.corner q.i) (ctx.T.corner q.j)
          (ctx.T.corner (ctx.leftCorner q hnh ho))) ∧
    (ctx.onSide (ctx.leftExitSide q hnh ho) ⟨e, i₁⟩ ∨
      ctx.onSide (ctx.rightExitSide q hnh ho) ⟨e, i₁⟩) := by
  obtain ⟨a, b, c, hface, hreg, hbd0, hbd1, hinside⟩ :=
    (ctx.W e).gap_face ctx.T ctx.hB ctx.hM ctx.hsub ctx.hcompat ctx.hmax g
  have hbd_i₀ : ctx.pt ⟨e, i₀⟩ ∈ triangleBoundary (ctx.T.corner a) (ctx.T.corner b) (ctx.T.corner c) := by
    rcases hend with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have hbd_i₁ : ctx.pt ⟨e, i₁⟩ ∈ triangleBoundary (ctx.T.corner a) (ctx.T.corner b) (ctx.T.corner c) := by
    rcases hend with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
  obtain ⟨r, hr⟩ := (ctx.T.faceBoundary_iff_side (p := (a, b, c))).mp hbd_i₀
  let p' := GenericTriangleSystem.faceRotation (a, b, c) r
  have hfp := ctx.T.faceRotation_empty (p := (a, b, c)) hface r
  have hop := ctx.T.faceRotation_open (p := (a, b, c)) hface r
  let qp : ctx.DSide := ⟨p'.1, p'.2.1, (hfp.indices_ne ctx.T).1, hfp.2.1⟩
  have hqp : ctx.onSide qp ⟨e, i₀⟩ := by
    change ctx.pt ⟨e, i₀⟩ ∈ closedSegment (ctx.T.corner (GenericTriangleSystem.faceRotation (a, b, c) r).1)
      (ctx.T.corner (GenericTriangleSystem.faceRotation (a, b, c) r).2.1)
    fin_cases r <;> exact hr
  have hq_eq : qp = q := by
    rcases ctx.onSide_unique_dSide hqp hq₀ with heq | heq
    · exact heq
    · exfalso
      obtain ⟨u, hu, hu_pos⟩ := hpos
      have hu_in : (ctx.X.val.curve e).toFun u ∈
          openTriangle (ctx.T.corner p'.1) (ctx.T.corner p'.2.1) (ctx.T.corner p'.2.2) :=
        hop.symm ▸ hinside u hu
      have hu_det := (triangle_positive_dets_of_mem _ _ _ _ hfp.1 hu_in).1
      have hi : p'.1 = q.j := congrArg DSide.i heq
      have hj : p'.2.1 = q.i := congrArg DSide.j heq
      rw [hi, hj, triangleDet_swap] at hu_det
      linarith
  have hi : p'.1 = q.i := congrArg DSide.i hq_eq
  have hj : p'.2.1 = q.j := congrArg DSide.j hq_eq
  have hfp_q : ctx.T.EmptyFace ctx.M q.i q.j p'.2.2 := by rwa [← hi, ← hj]
  have hk : p'.2.2 = ctx.leftCorner q hnh ho := ctx.leftCorner_unique q hnh ho hfp_q
  have hinside_q : ∀ u ∈ Set.Ioo ((ctx.W e).param g.castSucc) ((ctx.W e).param g.succ),
      (ctx.X.val.curve e).toFun u ∈
        openTriangle (ctx.T.corner q.i) (ctx.T.corner q.j)
          (ctx.T.corner (ctx.leftCorner q hnh ho)) := by
    intro u hu
    have hu' := hop.symm ▸ hinside u hu
    rwa [hi, hj, hk] at hu'
  refine ⟨hinside_q, ?_⟩
  have hbd_i₁_q : ctx.pt ⟨e, i₁⟩ ∈
      triangleBoundary (ctx.T.corner q.i) (ctx.T.corner q.j)
        (ctx.T.corner (ctx.leftCorner q hnh ho)) := by
    rw [← hi, ← hj, ← hk]
    change ctx.pt ⟨e, i₁⟩ ∈ triangleBoundary (ctx.T.corner (GenericTriangleSystem.faceRotation (a, b, c) r).1)
      (ctx.T.corner (GenericTriangleSystem.faceRotation (a, b, c) r).2.1)
      (ctx.T.corner (GenericTriangleSystem.faceRotation (a, b, c) r).2.2)
    fin_cases r <;> (
      simp only [GenericTriangleSystem.faceRotation, triangleBoundary, Set.mem_union] at hbd_i₁ ⊢
      tauto)
  rcases hbd_i₁_q with (hr' | hr') | hr'
  · exfalso
    have hface_q := ctx.leftCorner_emptyFace q hnh ho
    have hreg_q := ctx.leftCorner_sub_meshRegion q hnh ho
    have hL : (ctx.X.val.curve e).toFun ((ctx.W e).param g.castSucc) ∈
        closedSegment (ctx.T.corner q.i) (ctx.T.corner q.j) := by
      rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hq₀
      · exact hr'
    have hR : (ctx.X.val.curve e).toFun ((ctx.W e).param g.succ) ∈
        closedSegment (ctx.T.corner q.i) (ctx.T.corner q.j) := by
      rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hr'
      · exact hq₀
    have hne_q := hface_q.indices_ne ctx.T
    let ms : ctx.T.MeshTriangleSide ctx.M :=
      ⟨q.i, q.j, ctx.leftCorner q hnh ho, hne_q.1, hne_q.2.1, hne_q.2.2, hface_q.2.1, hreg_q⟩
    have h0 := ((ctx.W e).hit g.castSucc).1
    have h1 := ((ctx.W e).hit g.succ).1
    have hlt := (ctx.W e).param.strictMono (Fin.castSucc_lt_succ (i := g))
    exact (ctx.hr ms).false ⟨e,
      ⟨(ctx.W e).param g.castSucc, (ctx.W e).param g.succ, h0.1.le, hlt, h1.2.le⟩,
      h0.1, h1.2, hL, hR, hinside_q⟩
  · right
    change ctx.pt ⟨e, i₁⟩ ∈ closedSegment (ctx.T.corner (ctx.leftCorner q hnh ho)) (ctx.T.corner q.j)
    rw [closedSegment_symm]
    exact hr'
  · left
    change ctx.pt ⟨e, i₁⟩ ∈ closedSegment (ctx.T.corner q.i) (ctx.T.corner (ctx.leftCorner q hnh ho))
    rw [closedSegment_symm]
    exact hr'

theorem exitSide_det_neg_in_leftTriangle
    (q : ctx.DSide) (hnh : ¬ q.isInnerHoleEntry) (ho : ¬ q.isOuterHoleExit)
    (dir : Bool) {z : Point}
    (hz : z ∈ openTriangle (ctx.T.corner q.i) (ctx.T.corner q.j)
      (ctx.T.corner (ctx.leftCorner q hnh ho))) :
    triangleDet (ctx.T.corner (ctx.exitSide q hnh ho dir).i)
      (ctx.T.corner (ctx.exitSide q hnh ho dir).j) z < 0 := by
  obtain ⟨-, hjk, hki⟩ := triangle_positive_dets_of_mem _ _ _ z
    (ctx.leftCorner_emptyFace q hnh ho).1 hz
  cases dir
  · simp only [exitSide, Bool.false_eq_true, ↓reduceIte, leftExitSide]
    rw [triangleDet_swap]; linarith
  · simp only [exitSide, ↓reduceIte, rightExitSide]
    rw [triangleDet_swap]; linarith

/-- Advance one triangle across the unique empty mesh face to the left of `q`. -/
def stepPos (q : ctx.DSide) (h : ctx.Hit) (hq : ctx.onSide q h)
    (hnh : ¬ q.isInnerHoleEntry) :
    ctx.StepResult q h hnh (ctx.not_outerHoleExit_of_onSide hq) := by
  classical
  let ho := ctx.not_outerHoleExit_of_onSide hq
  by_cases hfwd : ctx.goingFwd q h = true
  · have hlt : h.2.val < (ctx.W h.1).m + 1 := ctx.fwd_lt_last_of_not_innerHole hq hnh hfwd
    let g : Fin ((ctx.W h.1).m + 1) := ⟨h.2.val, hlt⟩
    let i₁ : Fin ((ctx.W h.1).m + 2) := g.succ
    have hi₀ : h.2 = g.castSucc := Fin.ext rfl
    have hab : (ctx.W h.1).param g.castSucc < (ctx.W h.1).param g.succ :=
      (ctx.W h.1).param.strictMono (Fin.castSucc_lt_succ (i := g))
    have hpos : ∃ u ∈ Set.Ioo ((ctx.W h.1).param g.castSucc) ((ctx.W h.1).param g.succ),
        0 < triangleDet (ctx.T.corner q.i) (ctx.T.corner q.j) ((ctx.X.val.curve h.1).toFun u) := by
      obtain ⟨ε, hε, -, hR⟩ := (ctx.goingFwd_eq_true_iff q h).mp hfwd
      let d := min ((ctx.W h.1).param g.succ - (ctx.W h.1).param g.castSucc) ε
      have hd : 0 < d := lt_min (by linarith) hε
      let u := (ctx.W h.1).param g.castSucc + d / 2
      refine ⟨u, ⟨by dsimp only [u]; linarith, by dsimp only [u, d]; linarith [min_le_left ((ctx.W h.1).param g.succ - (ctx.W h.1).param g.castSucc) ε]⟩,
        hR u ⟨by rw [hi₀]; dsimp only [u]; linarith, by rw [hi₀]; dsimp only [u, d]; linarith [min_le_right ((ctx.W h.1).param g.succ - (ctx.W h.1).param g.castSucc) ε]⟩⟩
    have hq₀ : ctx.onSide q ⟨h.1, g.castSucc⟩ := by
      cases h; dsimp only at hi₀ hq; rwa [← hi₀]
    obtain ⟨hinside, hexit⟩ := ctx.gap_face_in_leftTriangle q hnh ho h.1 g g.castSucc i₁
      (Or.inl ⟨rfl, rfl⟩) hq₀ hpos
    let dir : Bool := decide (ctx.onSide (ctx.rightExitSide q hnh ho) ⟨h.1, i₁⟩)
    let nextHit : ctx.Hit := ⟨h.1, i₁⟩
    have hnext_on : ctx.onSide (ctx.exitSide q hnh ho dir) nextHit := by
      by_cases hr : ctx.onSide (ctx.rightExitSide q hnh ho) nextHit
      · have hdt : dir = true := decide_eq_true (show ctx.onSide (ctx.rightExitSide q hnh ho) ⟨h.1, i₁⟩ from hr)
        simp only [hdt, exitSide, ↓reduceIte]; exact hr
      · have hdf : dir = false := decide_eq_false (show ¬ ctx.onSide (ctx.rightExitSide q hnh ho) ⟨h.1, i₁⟩ from hr)
        simp only [hdf, exitSide, Bool.false_eq_true, ↓reduceIte]; exact hexit.resolve_right hr
    have hnext_fwd : ctx.goingFwd (ctx.exitSide q hnh ho dir) nextHit = true := by
      rw [ctx.goingFwd_eq_true_iff]
      refine (ctx.det_transverse_at_hit hnext_on).resolve_right ?_
      rintro ⟨ε, hε, hL, -⟩
      let d := min ((ctx.W h.1).param g.succ - (ctx.W h.1).param g.castSucc) ε
      have hd : 0 < d := lt_min (by linarith) hε
      let u := (ctx.W h.1).param g.succ - d / 2
      have hu : u ∈ Set.Ioo ((ctx.W h.1).param g.castSucc) ((ctx.W h.1).param g.succ) :=
        ⟨by dsimp only [u, d]; linarith [min_le_left ((ctx.W h.1).param g.succ - (ctx.W h.1).param g.castSucc) ε], by dsimp only [u]; linarith⟩
      have hneg := ctx.exitSide_det_neg_in_leftTriangle q hnh ho dir (hinside u hu)
      have hpos' := hL u ⟨by dsimp only [u, d, nextHit, i₁]; linarith [min_le_right ((ctx.W h.1).param g.succ - (ctx.W h.1).param g.castSucc) ε], by dsimp only [u, nextHit, i₁]; linarith⟩
      linarith
    exact
      { dir := dir
        nextHit := nextHit
        next_edge := rfl
        next_onSide := hnext_on
        next_goingFwd := hnext_fwd.trans hfwd.symm
        next_remSteps := by
          simp only [remSteps, hnext_fwd, hfwd, ↓reduceIte, nextHit, i₁, g, Fin.val_succ]
          omega
        next_idx_of_fwd := fun _ => rfl
        next_idx_of_bwd := fun hf => by simp [hfwd] at hf
        next_rev_not_hole := (ctx.exitSide_rev_not_hole_aux q hnh ho dir).1
        gapIdx := g
        gap_endpoints_of_fwd := fun _ => ⟨hi₀, rfl⟩
        gap_endpoints_of_bwd := fun hf => by simp [hfwd] at hf
        gap_inside := hinside }
  · have hbwd : ctx.goingFwd q h = false := Bool.eq_false_iff.mpr hfwd
    have hpos_idx : 0 < h.2.val := ctx.bwd_pos_of_not_innerHole hq hnh hbwd
    let g : Fin ((ctx.W h.1).m + 1) := ⟨h.2.val - 1, by omega⟩
    let i₁ : Fin ((ctx.W h.1).m + 2) := g.castSucc
    have hi₀ : h.2 = g.succ := Fin.ext (by simp [g]; omega)
    have hab : (ctx.W h.1).param g.castSucc < (ctx.W h.1).param g.succ :=
      (ctx.W h.1).param.strictMono (Fin.castSucc_lt_succ (i := g))
    have hpos : ∃ u ∈ Set.Ioo ((ctx.W h.1).param g.castSucc) ((ctx.W h.1).param g.succ),
        0 < triangleDet (ctx.T.corner q.i) (ctx.T.corner q.j) ((ctx.X.val.curve h.1).toFun u) := by
      obtain ⟨ε, hε, hL, -⟩ := (ctx.goingFwd_eq_false_iff hq).mp hbwd
      let d := min ((ctx.W h.1).param g.succ - (ctx.W h.1).param g.castSucc) ε
      have hd : 0 < d := lt_min (by linarith) hε
      let u := (ctx.W h.1).param g.succ - d / 2
      refine ⟨u, ⟨by dsimp only [u, d]; linarith [min_le_left ((ctx.W h.1).param g.succ - (ctx.W h.1).param g.castSucc) ε], by dsimp only [u]; linarith⟩,
        hL u ⟨by rw [hi₀]; dsimp only [u, d]; linarith [min_le_right ((ctx.W h.1).param g.succ - (ctx.W h.1).param g.castSucc) ε], by rw [hi₀]; dsimp only [u]; linarith⟩⟩
    have hq₀ : ctx.onSide q ⟨h.1, g.succ⟩ := by
      cases h; dsimp only at hi₀ hq; rwa [← hi₀]
    obtain ⟨hinside, hexit⟩ := ctx.gap_face_in_leftTriangle q hnh ho h.1 g g.succ i₁
      (Or.inr ⟨rfl, rfl⟩) hq₀ hpos
    let dir : Bool := decide (ctx.onSide (ctx.rightExitSide q hnh ho) ⟨h.1, i₁⟩)
    let nextHit : ctx.Hit := ⟨h.1, i₁⟩
    have hnext_on : ctx.onSide (ctx.exitSide q hnh ho dir) nextHit := by
      by_cases hr : ctx.onSide (ctx.rightExitSide q hnh ho) nextHit
      · have hdt : dir = true := decide_eq_true (show ctx.onSide (ctx.rightExitSide q hnh ho) ⟨h.1, i₁⟩ from hr)
        simp only [hdt, exitSide, ↓reduceIte]; exact hr
      · have hdf : dir = false := decide_eq_false (show ¬ ctx.onSide (ctx.rightExitSide q hnh ho) ⟨h.1, i₁⟩ from hr)
        simp only [hdf, exitSide, Bool.false_eq_true, ↓reduceIte]; exact hexit.resolve_right hr
    have hnext_bwd : ctx.goingFwd (ctx.exitSide q hnh ho dir) nextHit = false := by
      rw [ctx.goingFwd_eq_false_iff hnext_on]
      refine (ctx.det_transverse_at_hit hnext_on).resolve_left ?_
      rintro ⟨ε, hε, -, hR⟩
      let d := min ((ctx.W h.1).param g.succ - (ctx.W h.1).param g.castSucc) ε
      have hd : 0 < d := lt_min (by linarith) hε
      let u := (ctx.W h.1).param g.castSucc + d / 2
      have hu : u ∈ Set.Ioo ((ctx.W h.1).param g.castSucc) ((ctx.W h.1).param g.succ) :=
        ⟨by dsimp only [u]; linarith, by dsimp only [u, d]; linarith [min_le_left ((ctx.W h.1).param g.succ - (ctx.W h.1).param g.castSucc) ε]⟩
      have hneg := ctx.exitSide_det_neg_in_leftTriangle q hnh ho dir (hinside u hu)
      have hpos' := hR u ⟨by dsimp only [u, nextHit, i₁]; linarith, by dsimp only [u, d, nextHit, i₁]; linarith [min_le_right ((ctx.W h.1).param g.succ - (ctx.W h.1).param g.castSucc) ε]⟩
      linarith
    exact
      { dir := dir
        nextHit := nextHit
        next_edge := rfl
        next_onSide := hnext_on
        next_goingFwd := hnext_bwd.trans hbwd.symm
        next_remSteps := by
          simp only [remSteps, hnext_bwd, hbwd, Bool.false_eq_true, ↓reduceIte, nextHit, i₁, g,
            Fin.val_castSucc]
          omega
        next_idx_of_fwd := fun hf => by simp [hbwd] at hf
        next_idx_of_bwd := fun _ => by simp only [nextHit, i₁, g, Fin.val_castSucc]; omega
        next_rev_not_hole := (ctx.exitSide_rev_not_hole_aux q hnh ho dir).1
        gapIdx := g
        gap_endpoints_of_fwd := fun hf => by simp [hbwd] at hf
        gap_endpoints_of_bwd := fun _ => ⟨hi₀, rfl⟩
        gap_inside := hinside }

theorem exitSide_rev_leftCorner_and_return
    (q : ctx.DSide) (hnh : ¬ q.isInnerHoleEntry) (ho : ¬ q.isOuterHoleExit) (dir : Bool) :
    let q' := ctx.exitSide q hnh ho dir
    let h' := ctx.exitSide_rev_not_hole_aux q hnh ho dir
    ctx.exitSide q'.rev h'.1 h'.2 (!dir) = q.rev ∧
      ctx.exitSide q'.rev h'.1 h'.2 dir ≠ q ∧
      ctx.exitSide q'.rev h'.1 h'.2 dir ≠ q.rev := by
  intro q' h'
  have hf := ctx.leftCorner_emptyFace q hnh ho
  have ⟨hij, hjk, hik⟩ := hf.indices_ne ctx.T
  cases dir
  · have hlc : ctx.leftCorner q'.rev h'.1 h'.2 = q.j := by
      have hf2 : ctx.T.EmptyFace ctx.M q'.rev.i q'.rev.j q.j := (hf.cyclic ctx.T).cyclic ctx.T
      exact (ctx.leftCorner_unique q'.rev h'.1 h'.2 hf2).symm
    refine ⟨DSide.ext hlc rfl, ?_, ?_⟩
    · intro he
      exact hik.symm (congrArg DSide.i he)
    · intro he
      exact hjk.symm (congrArg DSide.i he)
  · have hlc : ctx.leftCorner q'.rev h'.1 h'.2 = q.i := by
      have hf1 : ctx.T.EmptyFace ctx.M q'.rev.i q'.rev.j q.i := hf.cyclic ctx.T
      exact (ctx.leftCorner_unique q'.rev h'.1 h'.2 hf1).symm
    refine ⟨DSide.ext rfl hlc, ?_, ?_⟩
    · intro he
      have hj := congrArg DSide.j he
      simp only [exitSide, ↓reduceIte, rightExitSide, DSide.rev, q'] at hj
      exact hjk.symm hj
    · intro he
      have hi := congrArg DSide.i he
      simp only [exitSide, ↓reduceIte, rightExitSide, DSide.rev] at hi
      change ctx.leftCorner q'.rev _ _ = q.j at hi
      rw [hlc] at hi
      exact hij hi

theorem stepPos_rev (q : ctx.DSide) (h : ctx.Hit) (hq : ctx.onSide q h)
    (hnh : ¬ q.isInnerHoleEntry) :
    let ho := ctx.not_outerHoleExit_of_onSide hq
    let st := ctx.stepPos q h hq hnh
    let q' := ctx.exitSide q hnh ho st.dir
    let st' := ctx.stepPos q'.rev st.nextHit ((ctx.onSide_rev q' st.nextHit).mpr st.next_onSide)
      st.next_rev_not_hole
    st'.dir = !st.dir ∧
      ctx.exitSide q'.rev st.next_rev_not_hole
        (ctx.not_outerHoleExit_of_onSide ((ctx.onSide_rev q' st.nextHit).mpr st.next_onSide))
        st'.dir = q.rev ∧
      st'.nextHit = h := by
  intro ho st q' st'
  have hqr := (ctx.onSide_rev q' st.nextHit).mpr st.next_onSide
  have hgf' : ctx.goingFwd q'.rev st.nextHit = !(ctx.goingFwd q h) := by
    rw [ctx.goingFwd_rev st.next_onSide, st.next_goingFwd]
  have hhit_eq : st'.nextHit = h := by
    have hedge : st'.nextHit.1 = h.1 := st'.next_edge.trans st.next_edge
    have hval : st'.nextHit.2.val = h.2.val := by
      cases hgf : ctx.goingFwd q h
      · have h1 := st.next_idx_of_bwd hgf
        have h2 := st'.next_idx_of_fwd (by simpa [hgf] using hgf')
        omega
      · have h1 := st.next_idx_of_fwd hgf
        have h2 := st'.next_idx_of_bwd (by simpa [hgf] using hgf')
        omega
    generalize st'.nextHit = p at hedge hval
    rcases p with ⟨e₁, i₁⟩
    rcases h with ⟨e₂, i₂⟩
    dsimp only at hedge hval
    subst hedge
    exact congrArg (Sigma.mk e₁) (Fin.ext hval)
  have ⟨hret, hne1, hne2⟩ := ctx.exitSide_rev_leftCorner_and_return q hnh ho st.dir
  have hdir_eq : st'.dir = !st.dir := by
    by_contra hne
    have hsame : st'.dir = st.dir := by
      cases h1 : st'.dir <;> cases h2 : st.dir <;> simp_all
    have hon : ctx.onSide (ctx.exitSide q'.rev st.next_rev_not_hole
        (ctx.not_outerHoleExit_of_onSide hqr) st.dir) h := by
      have := st'.next_onSide
      rw [hhit_eq] at this
      simpa only [hsame] using this
    rcases ctx.onSide_unique_dSide hon hq with he | he
    · exact hne1 he
    · exact hne2 he
  refine ⟨hdir_eq, ?_, hhit_eq⟩
  simp only [hdir_eq]
  exact hret

theorem stepPos_injective {q : ctx.DSide} {h₁ h₂ : ctx.Hit}
    (hq₁ : ctx.onSide q h₁) (hq₂ : ctx.onSide q h₂) (hnh : ¬ q.isInnerHoleEntry)
    (hdir : (ctx.stepPos q h₁ hq₁ hnh).dir = (ctx.stepPos q h₂ hq₂ hnh).dir)
    (hnext : (ctx.stepPos q h₁ hq₁ hnh).nextHit = (ctx.stepPos q h₂ hq₂ hnh).nextHit) :
    h₁ = h₂ := by
  have hr₁ := (ctx.stepPos_rev q h₁ hq₁ hnh).2.2
  have hr₂ := (ctx.stepPos_rev q h₂ hq₂ hnh).2.2
  have hcongr : ∀ {q₁ q₂ : ctx.DSide} {x₁ x₂ : ctx.Hit}
      (hx₁ : ctx.onSide q₁ x₁) (hx₂ : ctx.onSide q₂ x₂)
      (hn₁ : ¬ q₁.isInnerHoleEntry) (hn₂ : ¬ q₂.isInnerHoleEntry),
      q₁ = q₂ → x₁ = x₂ →
      (ctx.stepPos q₁ x₁ hx₁ hn₁).nextHit = (ctx.stepPos q₂ x₂ hx₂ hn₂).nextHit := by
    rintro q₁ q₂ x₁ x₂ hx₁ hx₂ hn₁ hn₂ rfl rfl; rfl
  have hqeq : (ctx.exitSide q hnh (ctx.not_outerHoleExit_of_onSide hq₁)
      (ctx.stepPos q h₁ hq₁ hnh).dir).rev =
      (ctx.exitSide q hnh (ctx.not_outerHoleExit_of_onSide hq₂)
      (ctx.stepPos q h₂ hq₂ hnh).dir).rev := by
    simp only [hdir]
  exact hr₁.symm.trans ((hcongr _ _ _ _ hqeq hnext).trans hr₂)

/-! ### Canonical forward-oriented side for each hit -/

theorem exists_fwdSide (h : ctx.Hit) :
    ∃ q : ctx.DSide, ctx.onSide q h ∧ ctx.goingFwd q h = true := by
  obtain ⟨q, hq⟩ := ctx.exists_dSide_of_hit h
  cases hf : ctx.goingFwd q h
  · exact ⟨q.rev, (ctx.onSide_rev q h).mpr hq, by rw [ctx.goingFwd_rev hq, hf]; rfl⟩
  · exact ⟨q, hq, hf⟩

def fwdSide (h : ctx.Hit) : ctx.DSide :=
  Classical.choose (ctx.exists_fwdSide h)

theorem fwdSide_onSide (h : ctx.Hit) : ctx.onSide (ctx.fwdSide h) h :=
  (Classical.choose_spec (ctx.exists_fwdSide h)).1

theorem fwdSide_goingFwd (h : ctx.Hit) : ctx.goingFwd (ctx.fwdSide h) h = true :=
  (Classical.choose_spec (ctx.exists_fwdSide h)).2

theorem fwdSide_unique {q : ctx.DSide} {h : ctx.Hit}
    (hq : ctx.onSide q h) (hfwd : ctx.goingFwd q h = true) :
    q = ctx.fwdSide h := by
  rcases ctx.onSide_unique_dSide hq (ctx.fwdSide_onSide h) with he | he
  · exact he
  · exfalso
    rw [he, ctx.goingFwd_rev (ctx.fwdSide_onSide h), ctx.fwdSide_goingFwd h] at hfwd
    cases hfwd

end PSS.Topology.NormalizedMeshCtx
