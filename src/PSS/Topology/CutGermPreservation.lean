module

public import PSS.Topology.MinimumReturnSelfAvoidance

@[expose] public section
noncomputable section
namespace PSS.Topology
variable {V : Type*} [LinearOrder V] {G : SimpleGraph V}

/-- Every retained cut hit has exactly its old local curve germ. -/
def Drawing.CutGermSubset (D' D : Drawing G) (K : Set Point) : Prop :=
  ∀ e t, t ∈ (D'.curve e).cutHitParams K →
    ∃ ε > 0, ∀ s ∈ Set.Ioo (t-ε) (t+ε), (D'.curve e).toFun s = (D.curve e).toFun s

theorem Drawing.cutGermSubset_event_subset {D' D : Drawing G} {K : Set Point}
    (h : D'.CutGermSubset D K) (e : Edge G) :
    (D'.curve e).cutHitParams K ⊆ (D.curve e).cutHitParams K := by
  intro t ht
  obtain ⟨ε,hε,he⟩ := h e t ht
  have heq := he t ⟨by linarith,by linarith⟩
  exact ⟨ht.1,heq ▸ ht.2⟩

theorem Drawing.cutGermSubset_trans {D'' D' D : Drawing G} {K : Set Point}
    (h₁ : D''.CutGermSubset D' K) (h₂ : D'.CutGermSubset D K) :
    D''.CutGermSubset D K := by
  intro e t ht
  obtain ⟨ε,hε,he⟩ := h₁ e t ht
  obtain ⟨δ,hδ,hd⟩ := h₂ e t (Drawing.cutGermSubset_event_subset h₁ e ht)
  refine ⟨min ε δ,lt_min hε hδ,?_⟩
  intro s hs
  have h1 := min_le_left ε δ
  have h2 := min_le_right ε δ
  exact (he s ⟨by linarith [hs.1],by linarith [hs.2]⟩).trans
    (hd s ⟨by linarith [hs.1],by linarith [hs.2]⟩)

theorem Arc.transverseAt_of_local_eq (a b : Arc) (t : ℝ) (ε : ℝ) (hε : 0 < ε)
    (he : ∀ s ∈ Set.Ioo (t-ε) (t+ε), b.toFun s = a.toFun s)
    (ht : a.TransverseAt t) : b.TransverseAt t := by
  obtain ⟨δ,hδ,h⟩ := ht
  have h1 := min_le_left ε δ
  have h2 := min_le_right ε δ
  refine ⟨min ε δ,lt_min hε hδ,?_⟩
  rcases h with h | h
  · left
    constructor
    · intro s hs
      rw [he s ⟨by linarith [hs.1],by linarith [hs.2]⟩]
      exact h.1 s ⟨by linarith [hs.1],hs.2⟩
    · intro s hs
      rw [he s ⟨by linarith [hs.1],by linarith [hs.2]⟩]
      exact h.2 s ⟨hs.1,by linarith [hs.2]⟩
  · right
    constructor
    · intro s hs
      rw [he s ⟨by linarith [hs.1],by linarith [hs.2]⟩]
      exact h.1 s ⟨by linarith [hs.1],hs.2⟩
    · intro s hs
      rw [he s ⟨by linarith [hs.1],by linarith [hs.2]⟩]
      exact h.2 s ⟨hs.1,by linarith [hs.2]⟩

theorem Drawing.transverse_preserved_of_cutGermSubset {D' D : Drawing G} {K : Set Point}
    (hg : D'.CutGermSubset D K) (a b : ℝ)
    (hsub : horizontalBase a b ⊆ K) (ht : D.StrongHorizontalTransverse a b) :
    D'.StrongHorizontalTransverse a b := by
  intro e t hi hm
  obtain ⟨ε,hε,he⟩ := hg e t ⟨hi,hsub hm⟩
  have hEq := he t ⟨by linarith,by linarith⟩
  exact Arc.transverseAt_of_local_eq _ _ t ε hε he (ht e t hi (hEq ▸ hm))

theorem Drawing.safe_splice_preserves_germs {V : Type*} [LinearOrder V]
    [Fintype V] {G : SimpleGraph V} (D : Drawing G) (e : Edge G)
    (J : ArcInterval) (C S : Set Point) (b : ℝ → Point)
    (hJ0 : 0 < J.lo) (hJ1 : J.hi < 1)
    (hc : Continuous b)
    (hlo : b J.lo = (D.curve e).toFun J.lo)
    (hhi : b J.hi = (D.curve e).toFun J.hi)
    (hi : Set.InjOn b (Set.Icc J.lo J.hi))
    (hsep : ∀ s ∈ Set.Icc J.lo J.hi, ∀ t ∈ Set.Icc (0:ℝ) 1,
      t ∉ Set.Icc J.lo J.hi → b s ≠ (D.curve e).toFun t)
    (hsafe : Disjoint S (D.nonCrossingObstacles e))
    (hin : ∀ t ∈ Set.Icc J.lo J.hi, b t ∈ S)
    (havoid : ∀ t ∈ Set.Icc J.lo J.hi, b t ∉ C)
    (hold : ∃ t ∈ Set.Icc J.lo J.hi, IsInteriorParam t ∧ (D.curve e).toFun t ∈ C)
    (hfin : ∀ f : Edge G, ((D.curve f).cutHitParams C).Finite) :
    ∃ D' : Drawing G,
      D'.vertexPoint = D.vertexPoint ∧
      (∀ f g, D'.Crosses f g → D.Crosses f g) ∧
      D'.CutGermSubset D C ∧
      ∃ hfin' : ∀ f : Edge G, ((D'.curve f).cutHitParams C).Finite,
        (∑ f : Edge G, (hfin' f).toFinset.card) <
          ∑ f : Edge G, (hfin f).toFinset.card := by
  let a := (D.curve e).splice J b hc hlo hhi hi hsep
  have hnew (t : ℝ) (ht : t ∈ Set.Icc J.lo J.hi) : a.toFun t = b t :=
    Set.piecewise_eq_of_mem _ _ _ ht
  have hout (t : ℝ) (ht : t ∉ Set.Icc J.lo J.hi) :
      a.toFun t = (D.curve e).toFun t := Set.piecewise_eq_of_notMem _ _ _ ht
  have ha0 : a.start = (D.curve e).start := hout 0 (by
    intro h; exact (not_le_of_gt hJ0) h.1)
  have ha1 : a.finish = (D.curve e).finish := hout 1 (by
    intro h; exact (not_le_of_gt hJ1) h.2)
  obtain ⟨D',hv,he,ho,hcross⟩ := D.exists_redrawing_in_safe_region e a J S
    ha0 ha1 hsafe (fun t _ ht => hout t ht)
    (fun t ht => (hnew t ht).symm ▸ hin t ht)
  obtain ⟨hf,hd⟩ := cutHitParams_card_lt_of_replacement (D.curve e) a J C
    (hfin e) (fun t _ ht => hout t ht)
    (fun t ht => (hnew t ht).symm ▸ havoid t ht) hold
  have hf' : ((D'.curve e).cutHitParams C).Finite := by rw [he]; exact hf
  have hd' : hf'.toFinset.card < (hfin e).toFinset.card := by
    have heq : hf'.toFinset = hf.toFinset := by
      ext t
      simp only [Set.Finite.mem_toFinset,he]
    rw [heq]
    exact hd
  have hg : D'.CutGermSubset D C := by
    intro f t ht
    by_cases hfe : f = e
    · subst f
      have hnot : t ∉ Set.Icc J.lo J.hi := by
        intro hm
        have hh := ht.2
        rw [he,hnew t hm] at hh
        exact havoid t hm hh
      obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp isClosed_Icc.isOpen_compl t hnot
      refine ⟨ε,hε,?_⟩
      intro s hs
      have hmem : s ∈ Metric.ball t ε := by
        rw [Metric.mem_ball,Real.dist_eq,abs_lt]
        exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
      rw [he,hout s (hball hmem)]
    · refine ⟨1,by norm_num,?_⟩
      intro s hs
      rw [ho f hfe]
  exact ⟨D',hv,hcross,hg,D.cutHitTotal_strict_decrease D' e C hfin hf' ho hd'⟩


theorem Drawing.horizontal_lune_redrawing_germs {V : Type*} [LinearOrder V] [Fintype V]
    {G : SimpleGraph V} (D : Drawing G) (e : Edge G)
    (u l h v R : ℝ) (C : Set Point)
    (hu : 0 ≤ u) (hul : u < l) (hlh : l < h) (hhv : h < v) (hv : v ≤ 1)
    (hl0 : ((D.curve e).toFun l).2 = 0) (hh0 : ((D.curve e).toFun h).2 = 0)
    (hpre : ∀ t ∈ Set.Ico u l, ((D.curve e).toFun t).2 < 0)
    (hpost : ∀ t ∈ Set.Ioc h v, ((D.curve e).toFun t).2 < 0)
    (hfar : Disjoint (horizontalBase ((D.curve e).toFun l).1 ((D.curve e).toFun h).1)
      ((D.curve e).toFun '' Set.Icc (0:ℝ) u ∪ (D.curve e).toFun '' Set.Icc v 1))
    (hR : 0 < R)
    (hsafe : Disjoint (Metric.thickening R
      (horizontalBase ((D.curve e).toFun l).1 ((D.curve e).toFun h).1))
      (D.nonCrossingObstacles e))
    (hcut : ∀ z ∈ Metric.thickening R
      (horizontalBase ((D.curve e).toFun l).1 ((D.curve e).toFun h).1),
      z.2 < 0 → z ∉ C)
    (hold : (D.curve e).toFun l ∈ C)
    (hfin : ∀ f : Edge G, ((D.curve f).cutHitParams C).Finite) :
    ∃ D' : Drawing G, D'.vertexPoint = D.vertexPoint ∧
      (∀ f g, D'.Crosses f g → D.Crosses f g) ∧
      D'.CutGermSubset D C ∧
      ∃ hfin' : ∀ f : Edge G, ((D'.curve f).cutHitParams C).Finite,
        (∑ f : Edge G, (hfin' f).toFinset.card) <
          ∑ f : Edge G, (hfin f).toFinset.card := by
  obtain ⟨J,b,hJ0,hJl,hJh,hJ1,hc,hlo,hhi,hi,hsep,hnear⟩ :=
    (D.curve e).exists_horizontal_shortcut u l h v R hu hul hlh hhv hv
      hl0 hh0 hpre hpost hfar hR
  exact D.safe_splice_preserves_germs e J C _ b hJ0 hJ1 hc hlo hhi hi hsep hsafe
    (fun t ht => (hnear t ht).1)
    (fun t ht => hcut _ (hnear t ht).1 (hnear t ht).2)
    ⟨l,⟨hJl.le,(hlh.trans hJh).le⟩,
      ⟨hu.trans_lt hul,(hlh.trans hhv).trans_le hv⟩,hold⟩ hfin


namespace SideReturn
variable [Fintype V]
theorem horizontal_return_improvement_germs
    (D : Drawing G) {a b c h : ℝ} (hh : 0 < h)
    (hend : ∀ e : Edge G, ∀ t : ℝ, IsInteriorParam t →
      (D.curve e).toFun t ∈ horizontalBase a b →
      a < ((D.curve e).toFun t).1 ∧ ((D.curve e).toFun t).1 < b)
    (hvside : ∀ v, D.vertexPoint v ∉ horizontalBase a b)
    (hvT : ∀ v, D.vertexPoint v ∉ horizontalTriangle a b c h)
    (htrans : D.StrongHorizontalTransverse a b)
    (K B : Set Point) (hB : IsClosed B)
    (hK : K = horizontalBase a b ∪ B)
    (hBside : ∀ z ∈ horizontalBase a b, a < z.1 → z.1 < b → z ∉ B)
    (hfin : ∀ e : Edge G, ((D.curve e).cutHitParams K).Finite)
    (hex : Nonempty (SideReturn D (horizontalBase a b) (horizontalTriangle a b c h))) :
    ∃ D' : Drawing G, D'.vertexPoint = D.vertexPoint ∧
      (∀ f g, D'.Crosses f g → D.Crosses f g) ∧
      D'.CutGermSubset D K ∧
      ∃ hfin' : ∀ f : Edge G, ((D'.curve f).cutHitParams K).Finite,
        (∑ f : Edge G, (hfin' f).toFinset.card) <
          ∑ f : Edge G, (hfin f).toFinset.card := by
  have hfinSide (e : Edge G) : ((D.curve e).cutHitParams (horizontalBase a b)).Finite :=
    (hfin e).subset (fun t ht => ⟨ht.1, hK.symm ▸ Or.inl ht.2⟩)
  let C := eventCoords D (horizontalBase a b) Prod.fst hfinSide
  obtain ⟨R,hmin⟩ := exists_minimum Prod.fst C hex
  have hC (P : SideReturn D (horizontalBase a b) (horizontalTriangle a b c h)) :
      ((D.curve P.edge).toFun P.J.lo).1 ∈ C ∧ ((D.curve P.edge).toFun P.J.hi).1 ∈ C :=
    P.endpoints_mem_eventCoords Prod.fst hfinSide
  have hc : Set.InjOn (Prod.fst : Point → ℝ) (horizontalBase a b) := by
    intro x hx y hy he
    exact Prod.ext he (hx.2.trans hy.2.symm)
  obtain ⟨U,hU,hUT,hfront,hvert,hout,he⟩ :=
    R.exists_horizontal_lune_region hh hend hvside hvT (D.strongHorizontalTransverse_imp a b htrans)
  have hsafe := R.safe_base_of_minimum Prod.fst C hc hC hmin U hU hUT hfront hvert hout he
  have hcomp := R.base_compact Prod.fst continuous_fst (horizontalBase_compact a b)
  obtain ⟨ρ,hρ,hρsafe⟩ := D.exists_safe_base_tube R.edge (R.base Prod.fst) hcomp hsafe
  let A := D.curve R.edge
  let l := R.J.lo
  let r := R.J.hi
  have hlI : IsInteriorParam l := ⟨R.lo_interior,R.J.lo_lt_hi.trans R.hi_interior⟩
  have hrI : IsInteriorParam r := ⟨R.lo_interior.trans R.J.lo_lt_hi,R.hi_interior⟩
  obtain ⟨u,v,hu,hul,hrv,hv,hpre,hpost⟩ :=
    A.negative_tails_of_return l r hlI.1 R.J.lo_lt_hi hrI.2
      (htrans R.edge l hlI R.lo_mem) (htrans R.edge r hrI R.hi_mem)
      (fun t ht => (R.inside t ht).1)
  have huNeg := hpre u ⟨le_rfl,hul⟩
  have hvNeg := hpost v ⟨hrv,le_rfl⟩
  have hstartB : A.toFun 0 ∉ R.base Prod.fst := by
    change A.start ∉ R.base Prod.fst
    rw [show A.start = D.vertexPoint R.edge.source from D.curve_start _]
    exact hvert _
  have hfinishB : A.toFun 1 ∉ R.base Prod.fst := by
    change A.finish ∉ R.base Prod.fst
    rw [show A.finish = D.vertexPoint R.edge.target from D.curve_finish _]
    exact hvert _
  have hstartT : A.toFun 0 ∉ horizontalTriangle a b c h := by
    change A.start ∉ horizontalTriangle a b c h
    rw [show A.start = D.vertexPoint R.edge.source from D.curve_start _]
    exact hvT _
  have hfinishT : A.toFun 1 ∉ horizontalTriangle a b c h := by
    change A.finish ∉ horizontalTriangle a b c h
    rw [show A.finish = D.vertexPoint R.edge.target from D.curve_finish _]
    exact hvT _
  have hwallL : Disjoint R.wall (A.toFun '' Set.Icc (0:ℝ) u) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
    have heq := A.injective_on_unit
      ⟨R.J.lo_nonneg.trans hs.1,hs.2.trans R.J.hi_le_one⟩
      ⟨ht.1,ht.2.trans ((hul.trans R.J.lo_lt_hi).le.trans R.J.hi_le_one)⟩ he.symm
    exact (not_lt_of_ge (heq ▸ hs.1)) (ht.2.trans_lt hul)
  have hwallR : Disjoint R.wall (A.toFun '' Set.Icc v 1) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
    have heq := A.injective_on_unit
      ⟨R.J.lo_nonneg.trans hs.1,hs.2.trans R.J.hi_le_one⟩
      ⟨(hrI.1.trans hrv).le.trans ht.1,ht.2⟩ he.symm
    have hh' : t ≤ r := heq ▸ hs.2
    exact (not_lt_of_ge hh') (hrv.trans_le ht.1)
  have hfarL := R.minimum_base_disjoint_window hh hend htrans C hC hmin R.edge 0 u
    le_rfl (hul.trans hlI.2).le hwallL hstartB
    (fun hz => huNeg.ne hz.1.2) hstartT (fun hz => (not_lt_of_ge huNeg.le) hz.1)
  have hfarR := R.minimum_base_disjoint_window hh hend htrans C hC hmin R.edge v 1
    (hrI.1.trans hrv).le le_rfl hwallR (fun hz => hvNeg.ne hz.1.2) hfinishB
    (fun hz => (not_lt_of_ge hvNeg.le) hz.1) hfinishT
  obtain ⟨hal,hlr,hrb,_,_,_⟩ := R.exists_sorted_wall hh hend
  have hbEq : R.base Prod.fst = horizontalBase (A.toFun l).1 (A.toFun r).1 := by
    ext z
    change ((z.1 ∈ Set.Icc (min a b) (max a b) ∧ z.2 = 0) ∧
      z.1 ∈ Set.Icc (R.leftCoord Prod.fst) (R.rightCoord Prod.fst)) ↔
      (z.1 ∈ Set.Icc (R.leftCoord Prod.fst) (R.rightCoord Prod.fst) ∧ z.2 = 0)
    have hab : a ≤ b := (hal.trans (hlr.trans hrb)).le
    rw [min_eq_left hab,max_eq_right hab]
    constructor
    · intro hz; exact ⟨hz.2,hz.1.2⟩
    · intro hz; exact ⟨⟨⟨hal.le.trans hz.1.1,hz.1.2.trans hrb.le⟩,hz.2⟩,hz.1⟩
  have hdisB : Disjoint (R.base Prod.fst) B := by
    apply Set.disjoint_left.mpr
    intro z hz
    exact hBside z hz.1 (hal.trans_le hz.2.1) (hz.2.2.trans_lt hrb)
  obtain ⟨eta,heta,hetaB⟩ := compact_clearance_tube hcomp hB hdisB
  let d := min ρ eta
  have hd : 0 < d := lt_min hρ heta
  have hsafe' : Disjoint (Metric.thickening d (R.base Prod.fst)) (D.nonCrossingObstacles R.edge) := by
    apply Set.disjoint_left.mpr
    intro z hz
    exact (Set.disjoint_left.mp hρsafe) (thickening_subset_of_radius_le (min_le_left ρ eta) hz)
  have hcut : ∀ z ∈ Metric.thickening d (R.base Prod.fst), z.2 < 0 → z ∉ K := by
    intro z hz hn hzK
    rw [hK] at hzK
    rcases hzK with hzS | hzB
    · exact hn.ne hzS.2
    · exact (Set.disjoint_left.mp hetaB) (thickening_subset_of_radius_le (min_le_right ρ eta) hz) hzB
  have hfar : Disjoint (horizontalBase (A.toFun l).1 (A.toFun r).1)
      (A.toFun '' Set.Icc (0:ℝ) u ∪ A.toFun '' Set.Icc v 1) := by
    rw [← hbEq]
    exact Disjoint.union_right hfarL hfarR
  rw [hbEq] at hsafe' hcut
  exact D.horizontal_lune_redrawing_germs R.edge u l r v d K hu.le hul R.J.lo_lt_hi hrv hv.le
    R.lo_mem.2 R.hi_mem.2 hpre hpost hfar hd hsafe' hcut
    (hK.symm ▸ Or.inl R.lo_mem) hfin


end SideReturn

/-- Total finite cut count, with proof irrelevance of the finiteness
witness incorporated in the dependent type of drawings. -/
def FiniteCutDrawing {V : Type*} [LinearOrder V] (G : SimpleGraph V) (K : Set Point) :=
  {D : Drawing G // ∀ e, ((D.curve e).cutHitParams K).Finite}

def FiniteCutDrawing.cost {V : Type*} [LinearOrder V] [Fintype V]
    {G : SimpleGraph V} {K : Set Point} (D : FiniteCutDrawing G K) : ℕ :=
  ∑ e : Edge G, (D.property e).toFinset.card

theorem Drawing.cutGermSubset_refl (D : Drawing G) (K : Set Point) :
    D.CutGermSubset D K := fun _ _ _ => ⟨1,by norm_num,fun _ _ => rfl⟩

/-- Minimize actual cut count while preserving all retained local cut
germs and introducing no new crossing pairs. -/
theorem exists_cut_minimum [Fintype V] (D : Drawing G) (K : Set Point)
    (hf : ∀ e, ((D.curve e).cutHitParams K).Finite) :
    ∃ X : FiniteCutDrawing G K,
      X.val.vertexPoint = D.vertexPoint ∧
      (∀ e f, X.val.Crosses e f → D.Crosses e f) ∧
      X.val.CutGermSubset D K ∧
      ∀ Y : FiniteCutDrawing G K,
        Y.val.vertexPoint = D.vertexPoint →
        (∀ e f, Y.val.Crosses e f → D.Crosses e f) →
        Y.val.CutGermSubset D K →
        X.cost ≤ Y.cost := by
  let P : FiniteCutDrawing G K → Prop := fun X =>
    X.val.vertexPoint = D.vertexPoint ∧
    (∀ e f, X.val.Crosses e f → D.Crosses e f) ∧ X.val.CutGermSubset D K
  obtain ⟨X,hX,hmin⟩ := exists_measure_minimum P FiniteCutDrawing.cost
    ⟨⟨D,hf⟩,rfl,fun _ _ h => h,D.cutGermSubset_refl K⟩
  exact ⟨X,hX.1,hX.2.1,hX.2.2,fun Y hv hc hg => hmin Y ⟨hv,hc,hg⟩⟩

/-- A finite family of horizontal triangles satisfying the local
cut-system hypotheses can be normalized simultaneously. No assumption
about the existence of the minimum-return surgery remains. -/
theorem no_horizontal_returns_at_cut_minimum [Fintype V]
    (D : Drawing G) (K : Set Point)
    (hf : ∀ e, ((D.curve e).cutHitParams K).Finite)
    (P : Type*) (a b c h : P → ℝ) (B : P → Set Point)
    (hh : ∀ i, 0 < h i)
    (hB : ∀ i, IsClosed (B i))
    (hK : ∀ i, K = horizontalBase (a i) (b i) ∪ B i)
    (hBside : ∀ i, ∀ z ∈ horizontalBase (a i) (b i),
      a i < z.1 → z.1 < b i → z ∉ B i)
    (hend : ∀ i, ∀ e : Edge G, ∀ t : ℝ, IsInteriorParam t →
      (D.curve e).toFun t ∈ horizontalBase (a i) (b i) →
      a i < ((D.curve e).toFun t).1 ∧ ((D.curve e).toFun t).1 < b i)
    (hvside : ∀ i v, D.vertexPoint v ∉ horizontalBase (a i) (b i))
    (hvT : ∀ i v, D.vertexPoint v ∉ horizontalTriangle (a i) (b i) (c i) (h i))
    (htrans : ∀ i, D.StrongHorizontalTransverse (a i) (b i)) :
    ∃ X : FiniteCutDrawing G K,
      X.val.vertexPoint = D.vertexPoint ∧
      (∀ e f, X.val.Crosses e f → D.Crosses e f) ∧
      X.val.CutGermSubset D K ∧
      ∀ i, IsEmpty (SideReturn X.val (horizontalBase (a i) (b i))
        (horizontalTriangle (a i) (b i) (c i) (h i))) := by
  obtain ⟨X,hv,hc,hg,hmin⟩ := exists_cut_minimum D K hf
  refine ⟨X,hv,hc,hg,?_⟩
  intro i
  constructor
  intro R
  have hs : horizontalBase (a i) (b i) ⊆ K := fun z hz => (hK i).symm ▸ Or.inl hz
  have hend' (e : Edge G) (t : ℝ) (hi : IsInteriorParam t)
      (ht : (X.val.curve e).toFun t ∈ horizontalBase (a i) (b i)) :
      a i < ((X.val.curve e).toFun t).1 ∧ ((X.val.curve e).toFun t).1 < b i := by
    obtain ⟨ε,hε,he⟩ := hg e t ⟨hi,hs ht⟩
    have heq := he t ⟨by linarith,by linarith⟩
    rw [heq]
    exact hend i e t hi (heq ▸ ht)
  obtain ⟨Y,hy,hcross,hgerm,hfY,hdec⟩ :=
    SideReturn.horizontal_return_improvement_germs X.val (hh i) hend'
      (by intro v; rw [hv]; exact hvside i v)
      (by intro v; rw [hv]; exact hvT i v)
      (Drawing.transverse_preserved_of_cutGermSubset hg _ _ hs (htrans i))
      K (B i) (hB i) (hK i) (hBside i) X.property ⟨R⟩
  let Z : FiniteCutDrawing G K := ⟨Y,hfY⟩
  have hh' := hmin Z (hy.trans hv)
    (fun e f hh => hc e f (hcross e f hh)) (Drawing.cutGermSubset_trans hgerm hg)
  exact (not_lt_of_ge hh') hdec

end PSS.Topology
