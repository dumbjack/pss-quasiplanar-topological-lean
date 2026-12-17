module

public import PSS.Topology.NormalizedMeshSetup
public import PSS.Topology.ActualDistinctSideTraversal
public import PSS.Topology.MeshLinearResources
public import PSS.Topology.MeshFaceCoverage

@[expose] public section

set_option maxHeartbeats 600000

noncomputable section

namespace PSS.Topology

open GenericTriangleSystem

/-- Bundled normalized maximal triangulated mesh together with the return-free
finite-cut redrawing `X` and chosen ordered cut traversals `W`. -/
structure NormalizedMeshCtx {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    (D : Drawing G) (C : ∀ e, (D.curve e).SimpleChain) (F : Set Point) where
  T : GenericTriangleSystem D C F
  M : Set (Set Point)
  hB : T.boundarySegments ⊆ M
  hM : M.Finite
  hsub : M ⊆ T.candidateSegments
  hcompat : M.Pairwise T.sideCompatibility
  hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
    ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner
  X : FiniteCutDrawing G (meshCuts M)
  hv : X.val.vertexPoint = D.vertexPoint
  hg : X.val.CutGermSubset D (meshCuts M)
  hn : X.val.NoCoincidentCutHits (meshCuts M)
  hF : D.chainVertices C ⊆ F
  hr : ∀ q : T.MeshTriangleSide M,
    IsEmpty (SideReturn X.val (closedSegment (T.corner q.i) (T.corner q.j))
      (openTriangle (T.corner q.i) (T.corner q.j) (T.corner q.k)))
  W : ∀ e : Edge G, T.OrderedCutTraversal M X.val e

namespace NormalizedMeshCtx

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
  {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
  (ctx : NormalizedMeshCtx D C F)

/-! ### Helper arithmetic for `closedTriangle` and `triangleDet` -/

private theorem mem_closedTriangle_nonneg_dets {A B C' z : Point}
    (hd : 0 < triangleDet A B C') (hz : z ∈ closedTriangle A B C' hd.ne') :
    0 ≤ triangleDet A B z ∧ 0 ≤ triangleDet B C' z ∧ 0 ≤ triangleDet C' A z := by
  obtain ⟨h1, h2, h3⟩ := hz
  have hc := triangleDet_chart_coordinates A B C' z hd.ne'
  refine ⟨?_, ?_, ?_⟩
  · have : 0 ≤ triangleDet A B z / triangleDet A B C' := hc.2.1 ▸ h2
    exact ((div_nonneg_iff.mp this).resolve_right (fun h => by linarith [h.2])).1
  · have : 0 ≤ triangleDet B C' z / triangleDet A B C' := by
      rw [← hc.2.2]; linarith
    exact ((div_nonneg_iff.mp this).resolve_right (fun h => by linarith [h.2])).1
  · have : 0 ≤ triangleDet C' A z / triangleDet A B C' := hc.1 ▸ h1
    exact ((div_nonneg_iff.mp this).resolve_right (fun h => by linarith [h.2])).1

theorem triangleDet_linear_combo_outer (P Q z : Point) :
    let A := ctx.T.A none
    let B := ctx.T.B none
    let H := ctx.T.H none
    let hd := (ctx.T.positive none).ne'
    let u := (triangleChart A B H hd z).1
    let v := (triangleChart A B H hd z).2
    triangleDet P Q z =
      (1 - u - v) * triangleDet P Q A + u * triangleDet P Q B + v * triangleDet P Q H := by
  intro A B H hd u v
  have hinv : triangleCoordinatesInv A B H (u, v) = z :=
    (triangleChart A B H hd).symm_apply_apply z
  have hz1 : z.1 = A.1 + u * (B.1 - A.1) + v * (H.1 - A.1) := by
    simpa only [triangleCoordinatesInv] using congrArg Prod.fst hinv.symm
  have hz2 : z.2 = A.2 + u * (B.2 - A.2) + v * (H.2 - A.2) := by
    simpa only [triangleCoordinatesInv] using congrArg Prod.snd hinv.symm
  simp only [triangleDet, hz1, hz2]
  ring

private theorem openTriangle_nonempty {A B C' : Point} (hd : triangleDet A B C' ≠ 0) :
    (openTriangle A B C').Nonempty := by
  refine ⟨(triangleChart A B C' hd).symm (1 / 3, 1 / 3), ?_⟩
  rw [mem_openTriangle_iff_chart A B C' _ hd, (triangleChart A B C' hd).apply_symm_apply]
  norm_num

private theorem openTriangle_convex {A B C' : Point} (hd : triangleDet A B C' ≠ 0) :
    Convex ℝ (openTriangle A B C') := by
  intro x hx y hy a b ha hb hab
  have hxy : a • x + b • y = segmentPoint x y b := by
    have ha' : 1 - b = a := by linarith
    apply Prod.ext <;> simp only [segmentPoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, ha']
  rw [hxy, mem_openTriangle_iff_chart A B C' _ hd, triangleChart_segmentPoint]
  obtain ⟨hx1, hx2, hx3⟩ := (mem_openTriangle_iff_chart A B C' x hd).mp hx
  obtain ⟨hy1, hy2, hy3⟩ := (mem_openTriangle_iff_chart A B C' y hd).mp hy
  simp only [segmentPoint]
  have ha' : 1 - b = a := by linarith
  rw [ha']
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have : b = 1 := by linarith
    subst this; exact ⟨by linarith, by linarith, by linarith⟩
  · refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

private theorem corner_mem_closed_openTriangle {A B C' : Point} (hd : 0 < triangleDet A B C') :
    A ∈ closure (openTriangle A B C') ∧
      B ∈ closure (openTriangle A B C') ∧
      C' ∈ closure (openTriangle A B C') := by
  have hmem (P : Point) (hP : P ∈ closedTriangle A B C' hd.ne') :
      P ∈ closure (openTriangle A B C') := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let m := (triangleChart A B C' hd.ne').symm (1 / 3, 1 / 3)
    have hcont : Continuous (fun t : ℝ => segmentPoint P m t) := by
      unfold segmentPoint; fun_prop
    have ht0 : segmentPoint P m 0 = P := by simp [segmentPoint]
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hcont 0 ε hε
    let t := min (1 / 2 : ℝ) (δ / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have ht_dist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      linarith [min_le_right (1 / 2 : ℝ) (δ / 2)]
    refine ⟨segmentPoint P m t, ?_, ?_⟩
    · rw [mem_openTriangle_iff_chart A B C' _ hd.ne', triangleChart_segmentPoint]
      have hm : triangleChart A B C' hd.ne' m = (1 / 3, 1 / 3) :=
        (triangleChart A B C' hd.ne').apply_symm_apply _
      obtain ⟨hp1, hp2, hp3⟩ := hP
      rw [hm]
      simp only [segmentPoint]
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · rw [dist_comm]
      have hb := hball t ht_dist
      rwa [ht0] at hb
  refine ⟨hmem A ?_, hmem B ?_, hmem C' ?_⟩
  · exact ⟨by simp [triangleChart, triangleCoordinates, triangleDet],
      by simp [triangleChart, triangleCoordinates, triangleDet],
      by simp [triangleChart, triangleCoordinates, triangleDet]⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp [triangleChart, triangleCoordinates, triangleDet]
    · have : (B.1 - A.1) * (C'.2 - A.2) - (B.2 - A.2) * (C'.1 - A.1) ≠ 0 := hd.ne'
      simp [div_self this]
    · ring_nf; norm_num
    · have : (B.1 - A.1) * (C'.2 - A.2) - (B.2 - A.2) * (C'.1 - A.1) ≠ 0 := hd.ne'
      simp [div_self this]; ring_nf; norm_num
  · refine ⟨?_, ?_, ?_⟩ <;> simp [triangleChart, triangleCoordinates, triangleDet]
    · ring_nf; norm_num
    · have : (B.1 - A.1) * (C'.2 - A.2) - (B.2 - A.2) * (C'.1 - A.1) ≠ 0 := hd.ne'
      simp [div_self this]
    · have : (B.1 - A.1) * (C'.2 - A.2) - (B.2 - A.2) * (C'.1 - A.1) ≠ 0 := hd.ne'
      simp [div_self this]; ring_nf; norm_num

private theorem isClosed_closedTriangle {A B C' : Point} (hd : triangleDet A B C' ≠ 0) :
    IsClosed (closedTriangle A B C' hd) := by
  have h1 : Continuous (fun z => (triangleChart A B C' hd z).1) :=
    continuous_fst.comp (triangleChart A B C' hd).continuous
  have h2 : Continuous (fun z => (triangleChart A B C' hd z).2) :=
    continuous_snd.comp (triangleChart A B C' hd).continuous
  have heq : closedTriangle A B C' hd =
      {z | 0 ≤ (triangleChart A B C' hd z).1} ∩
      {z | 0 ≤ (triangleChart A B C' hd z).2} ∩
      {z | (triangleChart A B C' hd z).1 + (triangleChart A B C' hd z).2 ≤ 1} := by
    ext z; simp [closedTriangle, and_assoc]
  rw [heq]
  exact ((isClosed_le continuous_const h1).inter (isClosed_le continuous_const h2)).inter
    (isClosed_le (h1.add h2) continuous_const)

/-! ### Directed mesh sides -/

/-- A directed selected side of the maximal triangulated mesh `M`. -/
@[ext]
structure DSide where
  i : Corner (V := V)
  j : Corner (V := V)
  ne : i ≠ j
  mem : closedSegment (ctx.T.corner i) (ctx.T.corner j) ∈ ctx.M

namespace DSide

variable {ctx}

def seg (q : ctx.DSide) : Set Point :=
  closedSegment (ctx.T.corner q.i) (ctx.T.corner q.j)

def rev (q : ctx.DSide) : ctx.DSide where
  i := q.j
  j := q.i
  ne := q.ne.symm
  mem := by rw [closedSegment_symm]; exact q.mem

@[simp] theorem rev_rev (q : ctx.DSide) : q.rev.rev = q := by
  cases q; rfl

theorem rev_ne (q : ctx.DSide) : q.rev ≠ q := by
  intro h
  exact q.ne (congrArg DSide.i h).symm

theorem seg_rev (q : ctx.DSide) : q.rev.seg = q.seg :=
  closedSegment_symm _ _

theorem corner_ne (q : ctx.DSide) : ctx.T.corner q.i ≠ ctx.T.corner q.j :=
  fun h => q.ne (ctx.T.corner_injective h)

/-- `q` is oriented so that the interior of vertex-hole `Δ_v` lies strictly on its left. -/
def isInnerHoleEntry (q : ctx.DSide) : Prop :=
  ∃ (v : V) (r : Fin 3), q.i = (some v, r) ∧ q.j = (some v, r + 1)

/-- `q` is oriented so that the exterior of the outer triangle lies strictly on its left. -/
def isOuterHoleExit (q : ctx.DSide) : Prop :=
  ∃ r : Fin 3, q.i = (none, r + 1) ∧ q.j = (none, r)

theorem not_both_innerHoleEntry (q : ctx.DSide) :
    ¬ (q.isInnerHoleEntry ∧ q.rev.isInnerHoleEntry) := by
  rintro ⟨⟨v₁, r₁, hi₁, hj₁⟩, ⟨v₂, r₂, hi₂, hj₂⟩⟩
  change q.j = (some v₂, r₂) at hi₂
  change q.i = (some v₂, r₂ + 1) at hj₂
  rw [hi₁] at hj₂
  rw [hj₁] at hi₂
  have hr₁ : r₁ = r₂ + 1 := congrArg Prod.snd hj₂
  have hr₂ : r₁ + 1 = r₂ := congrArg Prod.snd hi₂
  fin_cases r₂ <;> simp_all

theorem seg_eq_iff (q₁ q₂ : ctx.DSide) :
    q₁.seg = q₂.seg ↔ (q₁.i = q₂.i ∧ q₁.j = q₂.j) ∨ (q₁.i = q₂.j ∧ q₁.j = q₂.i) := by
  constructor
  · intro h
    have hi : q₁.i = q₂.i ∨ q₁.i = q₂.j := by
      by_contra hne
      push Not at hne
      have hm : ctx.T.corner q₁.i ∈ q₂.seg := h ▸ closedSegment_left _ _
      exact segment_no_endpoint_on_other
        (ctx.T.triples_generic q₂.i q₂.j q₁.i q₂.ne hne.2.symm hne.1.symm) hm
    have hj : q₁.j = q₂.i ∨ q₁.j = q₂.j := by
      by_contra hne
      push Not at hne
      have hm : ctx.T.corner q₁.j ∈ q₂.seg := h ▸ closedSegment_right _ _
      exact segment_no_endpoint_on_other
        (ctx.T.triples_generic q₂.i q₂.j q₁.j q₂.ne hne.2.symm hne.1.symm) hm
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact absurd (hi.trans hj.symm) q₁.ne
    · exact Or.inl ⟨hi, hj⟩
    · exact Or.inr ⟨hi, hj⟩
    · exact absurd (hi.trans hj.symm) q₁.ne
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · simp only [seg, h1, h2]
    · simp only [seg, h1, h2, closedSegment_symm]

end DSide

instance instDecidableEqDSide : DecidableEq ctx.DSide :=
  Classical.decEq _

instance instFintypeDSide : Fintype ctx.DSide := by
  classical
  haveI : Finite ctx.DSide :=
    Finite.of_injective (fun q : ctx.DSide => (q.i, q.j)) fun q₁ q₂ h => by
      exact DSide.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact Fintype.ofFinite _

theorem card_DSide_le :
    Fintype.card ctx.DSide ≤ 12 * Fintype.card (Option V × Fin 3) := by
  classical
  let f : ctx.DSide → ↥ctx.hM.toFinset × Bool := fun q =>
    (⟨q.seg, ctx.hM.mem_toFinset.mpr q.mem⟩,
      decide (cornerRank q.i < cornerRank q.j))
  have hf : Function.Injective f := by
    intro q₁ q₂ h
    have hseg : q₁.seg = q₂.seg := congrArg (fun p => p.1.val) h
    have hdir : decide (cornerRank q₁.i < cornerRank q₁.j) =
        decide (cornerRank q₂.i < cornerRank q₂.j) := congrArg Prod.snd h
    rcases (DSide.seg_eq_iff q₁ q₂).mp hseg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact DSide.ext h1 h2
    · exfalso
      rw [h1, h2] at hdir
      have hne : cornerRank q₂.j ≠ cornerRank q₂.i :=
        fun he => q₂.ne.symm (cornerRank_injective he)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hgt' : ¬ cornerRank q₂.i < cornerRank q₂.j := lt_asymm hlt
        simp [hlt, hgt'] at hdir
      · have hlt' : ¬ cornerRank q₂.j < cornerRank q₂.i := lt_asymm hgt
        simp [hgt, hlt'] at hdir
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at hc
  have hM := ctx.T.selectedSegments_card_le ctx.M ctx.hB ctx.hM ctx.hsub ctx.hcompat ctx.hmax
  change ctx.hM.toFinset.card ≤ 6 * Fintype.card (Option V × Fin 3) at hM
  omega

/-! ### Canonical non-hole mesh faces -/

def meshFaces : Finset (Triple (V := V)) := by
  classical
  exact (ctx.T.canonicalFaces ctx.M).filter (fun p =>
    openTriangle (ctx.T.corner p.1) (ctx.T.corner p.2.1) (ctx.T.corner p.2.2) ⊆ ctx.T.meshRegion)

theorem mem_meshFaces {p : Triple (V := V)} :
    p ∈ ctx.meshFaces ↔
      p ∈ ctx.T.canonicalFaces ctx.M ∧
        openTriangle (ctx.T.corner p.1) (ctx.T.corner p.2.1) (ctx.T.corner p.2.2) ⊆
          ctx.T.meshRegion := by
  classical
  simp [meshFaces]

theorem card_meshFaces_le :
    ctx.meshFaces.card ≤ 2 * Fintype.card (Option V × Fin 3) := by
  classical
  unfold meshFaces
  exact (Finset.card_filter_le _ _).trans (ctx.T.canonicalFaces_card_le ctx.M)

theorem exists_canonical_meshFace {a b c : Corner (V := V)}
    (hf : ctx.T.EmptyFace ctx.M a b c)
    (hreg : openTriangle (ctx.T.corner a) (ctx.T.corner b) (ctx.T.corner c) ⊆ ctx.T.meshRegion) :
    ∃ (p : ↥ctx.meshFaces) (r : Fin 3), faceRotation p.val r = (a, b, c) := by
  have ⟨hab, hbc, hac⟩ := hf.indices_ne ctx.T
  have rab : cornerRank a ≠ cornerRank b := fun h => hab (cornerRank_injective h)
  have rbc : cornerRank b ≠ cornerRank c := fun h => hbc (cornerRank_injective h)
  have rac : cornerRank a ≠ cornerRank c := fun h => hac (cornerRank_injective h)
  by_cases h1 : cornerRank a < cornerRank b ∧ cornerRank a < cornerRank c
  · refine ⟨⟨(a, b, c), ctx.mem_meshFaces.mpr
      ⟨ctx.T.mem_canonicalFaces.mpr ⟨hf, h1.1, h1.2⟩, hreg⟩⟩, 0, rfl⟩
  · by_cases h2 : cornerRank b < cornerRank c ∧ cornerRank b < cornerRank a
    · have hf1 : ctx.T.EmptyFace ctx.M b c a := hf.cyclic ctx.T
      have hreg1 : openTriangle (ctx.T.corner b) (ctx.T.corner c) (ctx.T.corner a) ⊆
          ctx.T.meshRegion := by
        rw [← openTriangle_cyclic_of_pos hf.1]; exact hreg
      refine ⟨⟨(b, c, a), ctx.mem_meshFaces.mpr
        ⟨ctx.T.mem_canonicalFaces.mpr ⟨hf1, h2.1, h2.2⟩, hreg1⟩⟩, 2, rfl⟩
    · have h3 : cornerRank c < cornerRank a ∧ cornerRank c < cornerRank b := by omega
      have hf2 : ctx.T.EmptyFace ctx.M c a b := (hf.cyclic ctx.T).cyclic ctx.T
      have hreg2 : openTriangle (ctx.T.corner c) (ctx.T.corner a) (ctx.T.corner b) ⊆
          ctx.T.meshRegion := by
        rw [← openTriangle_cyclic_of_pos (hf.cyclic ctx.T).1, ← openTriangle_cyclic_of_pos hf.1]
        exact hreg
      refine ⟨⟨(c, a, b), ctx.mem_meshFaces.mpr
        ⟨ctx.T.mem_canonicalFaces.mpr ⟨hf2, h3.1, h3.2⟩, hreg2⟩⟩, 1, rfl⟩

/-! ### Global traversal hits and side coordinates -/

abbrev Hit := Σ e : Edge G, Fin ((ctx.W e).m + 2)

def pt (h : ctx.Hit) : Point :=
  (ctx.X.val.curve h.1).toFun ((ctx.W h.1).param h.2)

def onSide (q : ctx.DSide) (h : ctx.Hit) : Prop :=
  ctx.pt h ∈ q.seg

theorem onSide_rev (q : ctx.DSide) (h : ctx.Hit) :
    ctx.onSide q.rev h ↔ ctx.onSide q h := by
  simp only [onSide, DSide.seg_rev]

abbrev SideHit (q : ctx.DSide) := { h : ctx.Hit // ctx.onSide q h }

theorem pt_mem_meshCuts (h : ctx.Hit) : ctx.pt h ∈ meshCuts ctx.M :=
  ((ctx.W h.1).hit h.2).2

theorem hit_isInterior (h : ctx.Hit) : IsInteriorParam ((ctx.W h.1).param h.2) :=
  ((ctx.W h.1).hit h.2).1

theorem pt_notMem_corners (h : ctx.Hit) : ctx.pt h ∉ Set.range ctx.T.corner :=
  ctx.T.normalized_corner_avoid ctx.M ctx.hB ctx.hsub ctx.hv ctx.hg ctx.hF h.1 _
    (Set.Ioo_subset_Icc_self (ctx.hit_isInterior h))

theorem pt_injective : Function.Injective ctx.pt := by
  rintro ⟨e₁, i₁⟩ ⟨e₂, i₂⟩ heq
  by_cases he : e₁ = e₂
  · subst he
    have hp := (ctx.X.val.curve e₁).injective_on_unit
      (Set.Ioo_subset_Icc_self ((ctx.W e₁).hit i₁).1)
      (Set.Ioo_subset_Icc_self ((ctx.W e₁).hit i₂).1) heq
    exact congrArg (Sigma.mk e₁) ((ctx.W e₁).param.injective hp)
  · exact absurd heq (ctx.hn e₁ e₂ he _ ((ctx.W e₁).hit i₁) _ ((ctx.W e₂).hit i₂))

theorem exists_dSide_of_hit (h : ctx.Hit) : ∃ q : ctx.DSide, ctx.onSide q h := by
  obtain ⟨⟨s, hsM⟩, hmem⟩ := Set.mem_iUnion.mp (ctx.pt_mem_meshCuts h)
  obtain ⟨⟨i, j, hij, rfl⟩, -⟩ := ctx.hsub hsM
  exact ⟨⟨i, j, hij, hsM⟩, hmem⟩

theorem onSide_unique_dSide {q₁ q₂ : ctx.DSide} {h : ctx.Hit}
    (h1 : ctx.onSide q₁ h) (h2 : ctx.onSide q₂ h) : q₁ = q₂ ∨ q₁ = q₂.rev := by
  have hseg : q₁.seg = q₂.seg := by
    by_contra hne
    exact ctx.pt_notMem_corners h (ctx.hcompat q₁.mem q₂.mem hne ⟨h1, h2⟩)
  rcases (DSide.seg_eq_iff q₁ q₂).mp hseg with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact Or.inl (DSide.ext hi hj)
  · exact Or.inr (DSide.ext hi hj)

def pos (q : ctx.DSide) (h : ctx.Hit) (hq : ctx.onSide q h) : ℝ :=
  Classical.choose hq

theorem pos_spec (q : ctx.DSide) (h : ctx.Hit) (hq : ctx.onSide q h) :
    segmentPoint (ctx.T.corner q.i) (ctx.T.corner q.j) (ctx.pos q h hq) = ctx.pt h :=
  (Classical.choose_spec hq).2

theorem pos_mem_Ioo (q : ctx.DSide) (h : ctx.Hit) (hq : ctx.onSide q h) :
    ctx.pos q h hq ∈ Set.Ioo (0 : ℝ) 1 := by
  have hcc : ctx.pos q h hq ∈ Set.Icc (0 : ℝ) 1 := (Classical.choose_spec hq).1
  refine ⟨lt_of_le_of_ne hcc.1 ?_, lt_of_le_of_ne hcc.2 ?_⟩
  · intro h0
    apply ctx.pt_notMem_corners h
    refine ⟨q.i, ?_⟩
    have hs := ctx.pos_spec q h hq
    rw [← h0, segmentPoint_zero] at hs
    exact hs
  · intro h1
    apply ctx.pt_notMem_corners h
    refine ⟨q.j, ?_⟩
    have hs := ctx.pos_spec q h hq
    rw [h1, segmentPoint_one] at hs
    exact hs

theorem pos_rev (q : ctx.DSide) (h : ctx.Hit) (hq : ctx.onSide q h) :
    ctx.pos q.rev h ((ctx.onSide_rev q h).mpr hq) = 1 - ctx.pos q h hq := by
  apply segmentPoint_injective (ctx.T.corner q.rev.i) (ctx.T.corner q.rev.j) q.rev.corner_ne
  rw [ctx.pos_spec]
  change _ = segmentPoint (ctx.T.corner q.j) (ctx.T.corner q.i) (1 - ctx.pos q h hq)
  rw [segmentPoint_reverse_parameter, sub_sub_cancel, ctx.pos_spec]

theorem pos_injective {q : ctx.DSide} {h₁ h₂ : ctx.Hit}
    (hq₁ : ctx.onSide q h₁) (hq₂ : ctx.onSide q h₂)
    (heq : ctx.pos q h₁ hq₁ = ctx.pos q h₂ hq₂) : h₁ = h₂ := by
  apply ctx.pt_injective
  rw [← ctx.pos_spec q h₁ hq₁, ← ctx.pos_spec q h₂ hq₂, heq]

theorem pos_eq_chart_fst {q : ctx.DSide} {h : ctx.Hit} (hq : ctx.onSide q h)
    (C' : Point) (hd : triangleDet (ctx.T.corner q.i) (ctx.T.corner q.j) C' ≠ 0) :
    (triangleChart (ctx.T.corner q.i) (ctx.T.corner q.j) C' hd (ctx.pt h)).1 =
      ctx.pos q h hq := by
  rw [← ctx.pos_spec q h hq, triangleChart_segmentPoint,
    triangleChart_A, triangleChart_B]
  simp [segmentPoint]

theorem pos_eq_chart_snd_AC {q : ctx.DSide} {h : ctx.Hit} (hq : ctx.onSide q h)
    (B' : Point) (hd : triangleDet (ctx.T.corner q.i) B' (ctx.T.corner q.j) ≠ 0) :
    (triangleChart (ctx.T.corner q.i) B' (ctx.T.corner q.j) hd (ctx.pt h)).2 =
      ctx.pos q h hq := by
  rw [← ctx.pos_spec q h hq, triangleChart_segmentPoint,
    triangleChart_A, triangleChart_C]
  simp [segmentPoint]

theorem one_sub_pos_eq_chart_snd_BC {q : ctx.DSide} {h : ctx.Hit} (hq : ctx.onSide q h)
    (A' : Point) (hd : triangleDet A' (ctx.T.corner q.j) (ctx.T.corner q.i) ≠ 0) :
    (triangleChart A' (ctx.T.corner q.j) (ctx.T.corner q.i) hd (ctx.pt h)).2 =
      1 - ctx.pos q h hq := by
  rw [← ctx.pos_spec q h hq, triangleChart_segmentPoint,
    triangleChart_C, triangleChart_B]
  simp [segmentPoint]

/-! ### Outer boundary exclusion and hole faces -/

theorem not_outer_of_onSide {r : Fin 3} {h : ctx.Hit} :
    ctx.pt h ∉ ctx.T.boundarySide (none, r) := by
  intro hm
  have ho := ctx.T.normalized_outer_contains ctx.M ctx.hB ctx.hsub ctx.hv ctx.hg h.1 _
    (Set.Ioo_subset_Icc_self (ctx.hit_isInterior h))
  exact Set.disjoint_left.mp (ctx.T.boundarySide_disjoint_own_open (none, r)) hm ho

theorem not_outerHoleExit_of_onSide {q : ctx.DSide} {h : ctx.Hit}
    (hq : ctx.onSide q h) : ¬ q.isOuterHoleExit := by
  rintro ⟨r, hi, hj⟩
  apply ctx.not_outer_of_onSide (r := r) (h := h)
  change ctx.pt h ∈ closedSegment (ctx.T.corner (none, r)) (ctx.T.corner (none, r + 1))
  rw [closedSegment_symm]
  simpa only [onSide, DSide.seg, hi, hj] using hq

theorem hole_emptyFace (v : V) (r : Fin 3) :
    ctx.T.EmptyFace ctx.M (some v, r) (some v, r + 1) (some v, r + 2) := by
  have h0 : ctx.T.EmptyFace ctx.M (some v, 0) (some v, 1) (some v, 2) := by
    refine ⟨ctx.T.positive (some v),
      ctx.hB ⟨(some v, 0), rfl⟩,
      by rw [closedSegment_symm]; exact ctx.hB ⟨(some v, 2), rfl⟩,
      ctx.hB ⟨(some v, 1), rfl⟩, ?_⟩
    intro s hs
    exact Set.disjoint_left.mpr fun z hzs hzo =>
      (ctx.hsub hs).2 hzs |>.2 (Set.mem_iUnion.mpr ⟨v, hzo⟩)
  fin_cases r
  · exact h0
  · exact h0.cyclic ctx.T
  · exact (h0.cyclic ctx.T).cyclic ctx.T

theorem exists_positive_corner_of_not_outer (q : ctx.DSide)
    (ho : ¬ q.isOuterHoleExit) :
    ∃ k : Corner (V := V),
      0 < triangleDet (ctx.T.corner q.i) (ctx.T.corner q.j) (ctx.T.corner k) := by
  by_contra hall
  push Not at hall
  have hd0 : triangleDet (ctx.T.corner q.i) (ctx.T.corner q.j) (ctx.T.A none) ≤ 0 :=
    hall (none, 0)
  have hd1 : triangleDet (ctx.T.corner q.i) (ctx.T.corner q.j) (ctx.T.B none) ≤ 0 :=
    hall (none, 1)
  have hd2 : triangleDet (ctx.T.corner q.i) (ctx.T.corner q.j) (ctx.T.H none) ≤ 0 :=
    hall (none, 2)
  have is_outer : ∀ c : Corner (V := V), c = q.i ∨ c = q.j → c.1 = none := by
    intro c hc
    have hcm : ctx.T.corner c ∈ ctx.T.triangleClosed none := by
      have hseg : ctx.T.corner c ∈ q.seg := by
        rcases hc with rfl | rfl
        · exact closedSegment_left _ _
        · exact closedSegment_right _ _
      exact ((ctx.hsub q.mem).2 hseg).1
    have hzero : triangleDet (ctx.T.corner q.i) (ctx.T.corner q.j) (ctx.T.corner c) = 0 := by
      rcases hc with rfl | rfl
      · exact triangleDet_self_left _ _
      · exact triangleDet_self_right _ _
    have hcomb := ctx.triangleDet_linear_combo_outer
      (ctx.T.corner q.i) (ctx.T.corner q.j) (ctx.T.corner c)
    dsimp only at hcomb
    rw [hzero] at hcomb
    obtain ⟨hu, hv, huv⟩ := hcm
    let u := (triangleChart (ctx.T.A none) (ctx.T.B none) (ctx.T.H none)
      (ctx.T.positive none).ne' (ctx.T.corner c)).1
    let v := (triangleChart (ctx.T.A none) (ctx.T.B none) (ctx.T.H none)
      (ctx.T.positive none).ne' (ctx.T.corner c)).2
    cases hce : c with
    | mk opt idx =>
      cases opt with
      | none => rfl
      | some w =>
        exfalso
        have hopen : ctx.T.corner c ∈ ctx.T.triangleOpen none := by
          rw [hce]
          exact ctx.T.outer_contains_closed_inner w
            (ctx.T.boundarySide_subset_closed (some w, idx) (closedSegment_left _ _))
        obtain ⟨hu', hv', huv'⟩ :=
          (mem_openTriangle_iff_chart (ctx.T.A none) (ctx.T.B none) (ctx.T.H none)
            (ctx.T.corner c) (ctx.T.positive none).ne').mp hopen
        have hz0 : triangleDet (ctx.T.corner q.i) (ctx.T.corner q.j) (ctx.T.A none) = 0 := by
          nlinarith
        have hz1 : triangleDet (ctx.T.corner q.i) (ctx.T.corner q.j) (ctx.T.B none) = 0 := by
          nlinarith
        have hz2 : triangleDet (ctx.T.corner q.i) (ctx.T.corner q.j) (ctx.T.H none) = 0 := by
          nlinarith
        have hc_in : ∀ r : Fin 3, (none, r) = q.i ∨ (none, r) = q.j := by
          intro r
          by_contra hnr
          push Not at hnr
          have hnz := ctx.T.triples_generic q.i q.j (none, r) q.ne hnr.2.symm hnr.1.symm
          fin_cases r <;> exact hnz (by assumption)
        rcases hc_in 0 with h0 | h0 <;> rcases hc_in 1 with h1 | h1 <;>
          rcases hc_in 2 with h2 | h2
        all_goals
          first
          | exact absurd (h0.trans h1.symm) (by simp)
          | exact absurd (h0.trans h2.symm) (by simp)
          | exact absurd (h1.trans h2.symm) (by simp)
  rcases hi_eq : q.i with ⟨oi, ri⟩
  rcases hj_eq : q.j with ⟨oj, rj⟩
  have hoi : oi = none := by
    have := is_outer q.i (Or.inl rfl); simpa [hi_eq] using this
  have hoj : oj = none := by
    have := is_outer q.j (Or.inr rfl); simpa [hj_eq] using this
  subst hoi; subst hoj
  have hpos := ctx.T.positive none
  have hne : ri ≠ rj := fun h => q.ne (by simp [hi_eq, hj_eq, h])
  rw [hi_eq, hj_eq] at hd0 hd1 hd2
  fin_cases ri <;> fin_cases rj
  · exact hne rfl
  · exact absurd hd2 (not_le.mpr hpos)
  · exact ho ⟨2, hi_eq, hj_eq⟩
  · exact ho ⟨0, hi_eq, hj_eq⟩
  · exact hne rfl
  · exact absurd hd0 (not_le.mpr (by rw [← triangleDet_cyclic]; exact hpos))
  · exact absurd hd1 (not_le.mpr (by rw [← triangleDet_cyclic, ← triangleDet_cyclic]; exact hpos))
  · exact ho ⟨1, hi_eq, hj_eq⟩
  · exact hne rfl

theorem left_triangle_unique_exists (q : ctx.DSide) (ho : ¬ q.isOuterHoleExit) :
    ∃! k : Corner (V := V), ctx.T.EmptyFace ctx.M q.i q.j k := by
  obtain ⟨k, hk, huniq⟩ := ctx.T.exists_unique_left_triangle ctx.M
    ctx.hB ctx.hM ctx.hsub ctx.hcompat ctx.hmax q.i q.j q.ne q.mem
    (ctx.exists_positive_corner_of_not_outer q ho)
  exact ⟨k, ⟨hk.1, q.mem, hk.2⟩, fun r hr => huniq r ⟨hr.1, hr.2.2⟩⟩

/-- Unique third corner forming an empty mesh triangle strictly to the left of `q`. -/
def leftCorner (q : ctx.DSide) (_hi : ¬ q.isInnerHoleEntry)
    (ho : ¬ q.isOuterHoleExit) : Corner (V := V) :=
  Classical.choose (ctx.left_triangle_unique_exists q ho)

theorem leftCorner_emptyFace (q : ctx.DSide) (hi : ¬ q.isInnerHoleEntry)
    (ho : ¬ q.isOuterHoleExit) :
    ctx.T.EmptyFace ctx.M q.i q.j (ctx.leftCorner q hi ho) :=
  (Classical.choose_spec (ctx.left_triangle_unique_exists q ho)).1

theorem leftCorner_unique (q : ctx.DSide) (hi : ¬ q.isInnerHoleEntry)
    (ho : ¬ q.isOuterHoleExit) {k : Corner (V := V)}
    (hf : ctx.T.EmptyFace ctx.M q.i q.j k) :
    k = ctx.leftCorner q hi ho :=
  (Classical.choose_spec (ctx.left_triangle_unique_exists q ho)).2 k hf

theorem leftCorner_sub_meshRegion (q : ctx.DSide) (hi : ¬ q.isInnerHoleEntry)
    (ho : ¬ q.isOuterHoleExit) :
    openTriangle (ctx.T.corner q.i) (ctx.T.corner q.j)
      (ctx.T.corner (ctx.leftCorner q hi ho)) ⊆ ctx.T.meshRegion := by
  set k := ctx.leftCorner q hi ho
  have hf := ctx.leftCorner_emptyFace q hi ho
  have hconv := closedTriangle_convex (ctx.T.A none) (ctx.T.B none) (ctx.T.H none)
    (ctx.T.positive none).ne'
  have hi_out : ctx.T.corner q.i ∈ ctx.T.triangleClosed none :=
    ((ctx.hsub hf.2.1).2 (closedSegment_left _ _)).1
  have hj_out : ctx.T.corner q.j ∈ ctx.T.triangleClosed none :=
    ((ctx.hsub hf.2.1).2 (closedSegment_right _ _)).1
  have hk_out : ctx.T.corner k ∈ ctx.T.triangleClosed none :=
    ((ctx.hsub hf.2.2.1).2 (closedSegment_right _ _)).1
  intro z hz
  refine ⟨?_, ?_⟩
  · obtain ⟨hu, hv, huv⟩ := (mem_openTriangle_iff_chart _ _ _ z hf.1.ne').mp hz
    set u := (triangleChart (ctx.T.corner q.i) (ctx.T.corner q.j) (ctx.T.corner k) hf.1.ne' z).1
    set v := (triangleChart (ctx.T.corner q.i) (ctx.T.corner q.j) (ctx.T.corner k) hf.1.ne' z).2
    have hinv : triangleCoordinatesInv (ctx.T.corner q.i) (ctx.T.corner q.j) (ctx.T.corner k)
        (u, v) = z := (triangleChart _ _ _ hf.1.ne').symm_apply_apply z
    have h12 : u + v > 0 := by linarith
    have hseg : (u / (u + v)) • ctx.T.corner q.j + (v / (u + v)) • ctx.T.corner k ∈
        ctx.T.triangleClosed none :=
      hconv hj_out hk_out (by positivity) (by positivity) (by field_simp)
    have hfull := hconv hi_out hseg (by linarith : 0 ≤ 1 - (u + v)) h12.le (by ring)
    have heq : (1 - (u + v)) • ctx.T.corner q.i +
        (u + v) • ((u / (u + v)) • ctx.T.corner q.j + (v / (u + v)) • ctx.T.corner k) = z := by
      have hz1 := congrArg Prod.fst hinv.symm
      have hz2 := congrArg Prod.snd hinv.symm
      simp only [triangleCoordinatesInv] at hz1 hz2
      apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul]
      · rw [hz1]; field_simp [h12.ne']; ring
      · rw [hz2]; field_simp [h12.ne']; ring
    rwa [← heq]
  · intro hv_mem
    obtain ⟨v, hzv⟩ := Set.mem_iUnion.mp hv_mem
    have hsub_open : openTriangle (ctx.T.corner q.i) (ctx.T.corner q.j) (ctx.T.corner k) ⊆
        ctx.T.triangleOpen (some v) := by
      intro w hw
      have hseg_in : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          segmentPoint z w t ∈ openTriangle (ctx.T.corner q.i) (ctx.T.corner q.j) (ctx.T.corner k) := by
        intro t ht
        have heq : segmentPoint z w t = (1 - t) • z + t • w := by
          apply Prod.ext <;> simp only [segmentPoint, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        rw [heq]
        exact openTriangle_convex hf.1.ne' hz hw (by linarith [ht.2]) ht.1 (by ring)
      have hcont : Continuous (segmentPoint z w) := by unfold segmentPoint; fun_prop
      have := triangle_membership_constant (convex_Icc (0 : ℝ) 1).isPreconnected
        (segmentPoint z w) hcont (ctx.T.A (some v)) (ctx.T.B (some v)) (ctx.T.H (some v))
        (ctx.T.positive (some v)).ne'
        (fun t ht hwb => by
          have hin := hseg_in t ht
          rcases hwb with (hr | hr) | hr
          · exact Set.disjoint_left.mp (hf.2.2.2.2 _ (ctx.hB ⟨(some v, 0), rfl⟩)) hr hin
          · exact Set.disjoint_left.mp (hf.2.2.2.2 _ (ctx.hB ⟨(some v, 1), rfl⟩)) hr hin
          · exact Set.disjoint_left.mp (hf.2.2.2.2 _ (ctx.hB ⟨(some v, 2), rfl⟩)) hr hin)
        ⟨le_rfl, zero_le_one⟩ (by rwa [segmentPoint_zero]) 1 ⟨zero_le_one, le_rfl⟩
      rwa [segmentPoint_one] at this
    have hsub_cl : closure (openTriangle (ctx.T.corner q.i) (ctx.T.corner q.j) (ctx.T.corner k)) ⊆
        ctx.T.triangleClosed (some v) :=
      closure_minimal (hsub_open.trans
        (openTriangle_subset_closedTriangle _ _ _ (ctx.T.positive (some v)).ne'))
        (isClosed_closedTriangle (ctx.T.positive (some v)).ne')
    have ⟨hci, hcj, hck⟩ := corner_mem_closed_openTriangle hf.1
    have corner_in_v : ∀ c : Corner (V := V),
        ctx.T.corner c ∈ ctx.T.triangleClosed (some v) → c.1 = some v := by
      rintro ⟨opt, idx⟩ hc
      cases opt with
      | none =>
        exfalso
        exact Set.disjoint_left.mp (ctx.T.boundarySide_disjoint_own_open (none, idx))
          (closedSegment_left _ _) (ctx.T.outer_contains_closed_inner v hc)
      | some w =>
        dsimp only
        congr 1
        by_contra hne
        exact Set.disjoint_left.mp (ctx.T.inner_closed_disjoint w v hne)
          (ctx.T.boundarySide_subset_closed (some w, idx) (closedSegment_left _ _)) hc
    rcases hi_eq : q.i with ⟨oi, ri⟩
    rcases hj_eq : q.j with ⟨oj, rj⟩
    rcases hk_eq : k with ⟨ok, rk⟩
    have hvi : oi = some v := by
      have := corner_in_v q.i (hsub_cl hci); simpa [hi_eq] using this
    have hvj : oj = some v := by
      have := corner_in_v q.j (hsub_cl hcj); simpa [hj_eq] using this
    have hvk : ok = some v := by
      have := corner_in_v k (hsub_cl hck); simpa [hk_eq] using this
    subst hvi; subst hvj; subst hvk
    have hdet : 0 < triangleDet (ctx.T.corner q.i) (ctx.T.corner q.j) (ctx.T.corner k) := hf.1
    rw [hi_eq, hj_eq, hk_eq] at hdet
    have hpv : 0 < triangleDet (ctx.T.corner (some v, 0)) (ctx.T.corner (some v, 1))
        (ctx.T.corner (some v, 2)) := ctx.T.positive (some v)
    have hneq := hf.indices_ne ctx.T
    have h12 : ri ≠ rj := fun h => hneq.1 (by simp [hi_eq, hj_eq, h])
    have h23 : rj ≠ rk := fun h => hneq.2.1 (by
      have : q.j = k := by simp [hj_eq, hk_eq, h]
      exact this)
    have h13 : ri ≠ rk := fun h => hneq.2.2 (by
      have : q.i = k := by simp [hi_eq, hk_eq, h]
      exact this)
    fin_cases ri <;> fin_cases rj <;> fin_cases rk
    all_goals first
      | exact absurd rfl h12
      | exact absurd rfl h23
      | exact absurd rfl h13
      | exact hi ⟨v, 0, hi_eq, hj_eq⟩
      | exact hi ⟨v, 1, hi_eq, hj_eq⟩
      | exact hi ⟨v, 2, hi_eq, hj_eq⟩
      | (dsimp only at hdet
         have h102 : triangleDet (ctx.T.corner (some v, 1)) (ctx.T.corner (some v, 0))
             (ctx.T.corner (some v, 2)) < 0 := by
           rw [triangleDet_swap]; linarith
         have h021 : triangleDet (ctx.T.corner (some v, 0)) (ctx.T.corner (some v, 2))
             (ctx.T.corner (some v, 1)) < 0 := by
           rw [← triangleDet_cyclic]; exact h102
         have h210 : triangleDet (ctx.T.corner (some v, 2)) (ctx.T.corner (some v, 1))
             (ctx.T.corner (some v, 0)) < 0 := by
           rw [← triangleDet_cyclic]; exact h021
         first | exact absurd hdet h021.not_gt | exact absurd hdet h210.not_gt | exact absurd hdet h102.not_gt)

theorem not_hole_of_emptyFace_sub_meshRegion {a b c : Corner (V := V)}
    (hf : ctx.T.EmptyFace ctx.M a b c)
    (hreg : openTriangle (ctx.T.corner a) (ctx.T.corner b) (ctx.T.corner c) ⊆ ctx.T.meshRegion)
    (q : ctx.DSide) (hqi : q.i = a) (hqj : q.j = b) :
    ¬ q.isInnerHoleEntry ∧ ¬ q.isOuterHoleExit := by
  have hne : ¬ q.isOuterHoleExit := by
    rintro ⟨r, hi, hj⟩
    rw [hqi] at hi; rw [hqj] at hj
    obtain ⟨z, hz⟩ := openTriangle_nonempty hf.1.ne'
    have hzd := (triangle_positive_dets_of_mem _ _ _ z hf.1 hz).1
    have hzo := mem_closedTriangle_nonneg_dets (ctx.T.positive none) (hreg hz).1
    rw [hi, hj] at hzd
    fin_cases r
    · rw [triangleDet_swap] at hzd
      change 0 < -triangleDet (ctx.T.corner (none, 0)) (ctx.T.corner (none, 1)) z at hzd
      linarith [hzo.1]
    · rw [triangleDet_swap] at hzd
      change 0 < -triangleDet (ctx.T.corner (none, 1)) (ctx.T.corner (none, 2)) z at hzd
      linarith [hzo.2.1]
    · rw [triangleDet_swap] at hzd
      change 0 < -triangleDet (ctx.T.corner (none, 2)) (ctx.T.corner (none, 0)) z at hzd
      linarith [hzo.2.2]
  refine ⟨?_, hne⟩
  rintro ⟨v, r, hi, hj⟩
  rw [hqi] at hi; rw [hqj] at hj
  subst hi; subst hj
  have hhole := ctx.hole_emptyFace v r
  have hc : c = (some v, r + 2) := by
    obtain ⟨k, _, huniq⟩ := ctx.T.exists_unique_left_triangle ctx.M
      ctx.hB ctx.hM ctx.hsub ctx.hcompat ctx.hmax (some v, r) (some v, r + 1)
      (by intro h; have := congrArg Prod.snd h; fin_cases r <;> simp at this)
      hf.2.1 ⟨(some v, r + 2), hhole.1⟩
    exact (huniq c ⟨hf.1, hf.2.2⟩).trans (huniq (some v, r + 2) ⟨hhole.1, hhole.2.2⟩).symm
  subst hc
  have hopen : openTriangle (ctx.T.corner (some v, r)) (ctx.T.corner (some v, r + 1))
      (ctx.T.corner (some v, r + 2)) = ctx.T.triangleOpen (some v) := by
    fin_cases r
    · rfl
    · exact (openTriangle_cyclic_of_pos (ctx.T.positive (some v))).symm
    · exact (openTriangle_cyclic_of_pos (by
        rw [← triangleDet_cyclic]; exact ctx.T.positive (some v))).symm.trans
        (openTriangle_cyclic_of_pos (ctx.T.positive (some v))).symm
  have hv := ctx.T.center_inside v
  exact (hreg (hopen ▸ hv)).2 (Set.mem_iUnion.mpr ⟨v, hv⟩)

/-! ### Inner hole endpoint classification -/

theorem onSide_innerHole_endpoint {v : V} {r : Fin 3} {e : Edge G}
    {idx : Fin ((ctx.W e).m + 2)}
    (hm : ctx.pt ⟨e, idx⟩ ∈ ctx.T.boundarySide (some v, r)) :
    (v = e.source ∧ idx = 0) ∨ (v = e.target ∧ idx = Fin.last ((ctx.W e).m + 1)) := by
  have htb : (ctx.X.val.curve e).toFun ((ctx.W e).param idx) ∈
      triangleBoundary (ctx.T.A (some v)) (ctx.T.B (some v)) (ctx.T.H (some v)) :=
    ctx.T.boundarySide_subset_triangleBoundary (some v, r) hm
  have hcc : (ctx.W e).param idx ∈ Set.Icc (0 : ℝ) 1 :=
    Set.Ioo_subset_Icc_self ((ctx.W e).hit idx).1
  by_cases hvs : v = e.source
  · subst hvs
    obtain ⟨s, -, -, -, -, -, -, hsu, -, -, -, -, -⟩ :=
      ctx.T.normalized_endpoint_phases ctx.M ctx.hB ctx.hsub ctx.hv ctx.hg ctx.hF e
    have h1 := hsu _ hcc htb
    have h0 := hsu _ (Set.Ioo_subset_Icc_self ((ctx.W e).hit 0).1) (ctx.W e).source_boundary
    exact Or.inl ⟨rfl, (ctx.W e).param.injective (h1.trans h0.symm)⟩
  by_cases hvt : v = e.target
  · subst hvt
    obtain ⟨-, t, -, -, -, -, -, -, htu, -, -, -, -⟩ :=
      ctx.T.normalized_endpoint_phases ctx.M ctx.hB ctx.hsub ctx.hv ctx.hg ctx.hF e
    have h1 := htu _ hcc htb
    have hL := htu _ (Set.Ioo_subset_Icc_self ((ctx.W e).hit (Fin.last _)).1)
      (ctx.W e).target_boundary
    exact Or.inr ⟨rfl, (ctx.W e).param.injective (h1.trans hL.symm)⟩
  exfalso
  have he := (ctx.T.boundaryHit_inherited ctx.M ctx.hB ctx.hsub ctx.hv ctx.hg e
    (some v) _ hcc htb).2
  exact Set.disjoint_left.mp
    ((ctx.T.toVertexTriangleSystem ctx.hF).nonincident_disjoint v e hvs hvt)
    (triangleBoundary_subset_closedTriangle _ _ _ _ (he ▸ htb))
    ⟨(ctx.W e).param idx, hcc, rfl⟩

theorem exists_boundarySide_of_source (e : Edge G) :
    ∃ r : Fin 3, ctx.pt ⟨e, 0⟩ ∈ ctx.T.boundarySide (some e.source, r) := by
  have hb := (ctx.W e).source_boundary
  rcases hb with (h | h) | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩

theorem exists_boundarySide_of_target (e : Edge G) :
    ∃ r : Fin 3, ctx.pt ⟨e, Fin.last ((ctx.W e).m + 1)⟩ ∈
      ctx.T.boundarySide (some e.target, r) := by
  have hb := (ctx.W e).target_boundary
  rcases hb with (h | h) | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩

theorem interior_idx_of_not_hole {q : ctx.DSide} {h : ctx.Hit}
    (hq : ctx.onSide q h) (h1 : ¬ q.isInnerHoleEntry) (h2 : ¬ q.rev.isInnerHoleEntry) :
    h.2 ≠ 0 ∧ h.2 ≠ Fin.last ((ctx.W h.1).m + 1) := by
  rcases h with ⟨e, idx⟩
  constructor
  · intro h0
    dsimp only at h0
    rw [h0] at hq
    obtain ⟨r, hr⟩ := ctx.exists_boundarySide_of_source e
    let q₀ : ctx.DSide := ⟨(some e.source, r), (some e.source, r + 1),
      by intro he; have := congrArg Prod.snd he; fin_cases r <;> simp at this,
      ctx.hB ⟨(some e.source, r), rfl⟩⟩
    rcases ctx.onSide_unique_dSide hq hr (q₂ := q₀) with rfl | rfl
    · exact h1 ⟨e.source, r, rfl, rfl⟩
    · exact h2 ⟨e.source, r, rfl, rfl⟩
  · intro hL
    dsimp only at hL
    rw [hL] at hq
    obtain ⟨r, hr⟩ := ctx.exists_boundarySide_of_target e
    let q₀ : ctx.DSide := ⟨(some e.target, r), (some e.target, r + 1),
      by intro he; have := congrArg Prod.snd he; fin_cases r <;> simp at this,
      ctx.hB ⟨(some e.target, r), rfl⟩⟩
    rcases ctx.onSide_unique_dSide hq hr (q₂ := q₀) with rfl | rfl
    · exact h1 ⟨e.target, r, rfl, rfl⟩
    · exact h2 ⟨e.target, r, rfl, rfl⟩

end NormalizedMeshCtx

end PSS.Topology
