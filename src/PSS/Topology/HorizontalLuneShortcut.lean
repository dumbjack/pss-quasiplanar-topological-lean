module

public import PSS.Topology.MinimalBaseReturn

@[expose] public section

noncomputable section
namespace PSS.Topology

/-- A continuous negative tail approaching height zero admits a first
hit of any sufficiently small negative level, as close to its end as
desired. The retained tail before the hit is strictly below that level. -/
theorem first_negative_level_near_end (f : ℝ → ℝ) (hf : Continuous f)
    (u v ε : ℝ) (huv : u < v) (hε : 0 < ε)
    (hv : f v = 0) (hneg : ∀ t ∈ Set.Ico u v, f t < 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ < d →
      ∃ s ∈ Set.Ioo u v, v-s < ε ∧ f s = -δ ∧
        ∀ t ∈ Set.Ico u s, f t < -δ := by
  let w := max u (v-ε/2)
  have huw : u ≤ w := le_max_left _ _
  have hwv : w < v := max_lt huv (by linarith)
  have hnear : v-w < ε := by
    have h := le_max_right u (v-ε/2)
    change v-ε/2 ≤ w at h
    linarith
  obtain ⟨q,hq,hqmax⟩ := (isCompact_Icc (α := ℝ) (a := u) (b := w)).exists_isMaxOn
    ⟨u,le_rfl,huw⟩ (hf.continuousOn)
  have hqn : f q < 0 := hneg q ⟨hq.1,hq.2.trans_lt hwv⟩
  refine ⟨-f q,by linarith,?_⟩
  intro δ hδ hδd
  have hbelow (t : ℝ) (ht : t ∈ Set.Icc u w) : f t < -δ := by
    have hh := hqmax ht
    change f t ≤ f q at hh
    linarith
  obtain ⟨s₀,hs₀,hs₀eq⟩ := intermediate_value_Icc huv.le hf.continuousOn
    (show -δ ∈ Set.Icc (f u) (f v) from
      ⟨(hbelow u ⟨le_rfl,huw⟩).le,by rw [hv]; linarith⟩)
  let K := Set.Icc u v ∩ f ⁻¹' {-δ}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  obtain ⟨s,hs,hsmin⟩ := hK.exists_isMinOn ⟨s₀,hs₀,hs₀eq⟩ continuous_id.continuousOn
  have hseq : f s = -δ := hs.2
  have hws : w < s := by
    by_contra! h
    have hh := hbelow s ⟨hs.1.1,h⟩
    linarith
  have hsv : s < v := lt_of_le_of_ne hs.1.2 (by intro h; rw [h,hv] at hseq; linarith)
  refine ⟨s,⟨huw.trans_lt hws,hsv⟩,by linarith,hseq,?_⟩
  intro t ht
  by_contra! hn
  obtain ⟨r,hr,hreq⟩ := intermediate_value_Icc (ht.1) hf.continuousOn
    (show -δ ∈ Set.Icc (f u) (f t) from ⟨(hbelow u ⟨le_rfl,huw⟩).le,hn⟩)
  have hrK : r ∈ K := ⟨⟨hr.1,hr.2.trans (ht.2.le.trans hsv.le)⟩,hreq⟩
  have hh := hsmin hrK
  change s ≤ r at hh
  exact (not_lt_of_ge (hh.trans hr.2)) ht.2

/-- Time reversal gives the symmetric last-hit construction. -/
theorem last_negative_level_near_start (f : ℝ → ℝ) (hf : Continuous f)
    (u v ε : ℝ) (huv : u < v) (hε : 0 < ε)
    (hu : f u = 0) (hneg : ∀ t ∈ Set.Ioc u v, f t < 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ < d →
      ∃ s ∈ Set.Ioo u v, s-u < ε ∧ f s = -δ ∧
        ∀ t ∈ Set.Ioc s v, f t < -δ := by
  let g : ℝ → ℝ := fun t => f (-t)
  have hg : Continuous g := hf.comp continuous_neg
  obtain ⟨d,hd,h⟩ := first_negative_level_near_end g hg (-v) (-u) ε
    (by linarith) hε (by simp [g,hu]) (by
      intro t ht
      exact hneg (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  refine ⟨d,hd,?_⟩
  intro δ hδ hδd
  obtain ⟨s,hs,hn,he,ht⟩ := h δ hδ hδd
  refine ⟨-s,⟨by linarith [hs.2],by linarith [hs.1]⟩,by linarith,he,?_⟩
  intro t hmem
  have hh := ht (-t) ⟨by linarith [hmem.2],by linarith [hmem.1]⟩
  simpa [g] using hh


/-- The horizontal base between two points of height zero. -/
def horizontalBase (x y : ℝ) : Set Point :=
  Set.Icc (min x y) (max x y) ×ˢ ({0} : Set ℝ)

theorem horizontalBase_compact (x y : ℝ) : IsCompact (horizontalBase x y) :=
  isCompact_Icc.prod isCompact_singleton

theorem horizontalBase_interp_mem (x y t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((1-t)*x+t*y, (0:ℝ)) ∈ horizontalBase x y := by
  refine ⟨⟨?_,?_⟩,rfl⟩
  · have h₁ := mul_le_mul_of_nonneg_left (min_le_left x y) (sub_nonneg.mpr ht.2)
    have h₂ := mul_le_mul_of_nonneg_left (min_le_right x y) ht.1
    nlinarith
  · have h₁ := mul_le_mul_of_nonneg_left (le_max_left x y) (sub_nonneg.mpr ht.2)
    have h₂ := mul_le_mul_of_nonneg_left (le_max_right x y) ht.1
    nlinarith

theorem compact_clearance_tube {A B : Set Point}
    (ha : IsCompact A) (hb : IsClosed B) (hdis : Disjoint A B) :
    ∃ r : ℝ, 0 < r ∧ Disjoint (Metric.thickening r A) B := by
  obtain ⟨r,hr,hsep⟩ := Metric.exists_pos_forall_lt_edist ha hb hdis
  refine ⟨r,hr,Set.disjoint_left.mpr ?_⟩
  intro x hx ho
  obtain ⟨z,hz,hd⟩ := Metric.mem_thickening_iff.mp hx
  have h := hsep z hz x ho
  rw [edist_dist,dist_comm z x] at h
  exact (not_lt_of_ge (show ENNReal.ofReal (dist x z) ≤ ENNReal.ofReal r from
    ENNReal.ofReal_le_ofReal hd.le)) (by simpa using h)

theorem thickening_subset_of_radius_le {A : Set Point} {r R : ℝ} (h : r ≤ R) :
    Metric.thickening r A ⊆ Metric.thickening R A := by
  intro x hx
  obtain ⟨z,hz,hd⟩ := Metric.mem_thickening_iff.mp hx
  exact Metric.mem_thickening_iff.mpr ⟨z,hz,hd.trans_le h⟩

/-- A genuinely constructed shortcut for a return across a horizontal
side. The old tails are strictly below the side on their local windows;
the far retained trace misses the base. No straightness of tails and no
monotonicity are assumed. The new connector is horizontal at a small
negative height, and is disjoint from all retained old parameters. -/
theorem Arc.exists_horizontal_shortcut (a : Arc) (u l h v R : ℝ)
    (hu : 0 ≤ u) (hul : u < l) (hlh : l < h) (hhv : h < v) (hv : v ≤ 1)
    (hl0 : (a.toFun l).2 = 0) (hh0 : (a.toFun h).2 = 0)
    (hpre : ∀ t ∈ Set.Ico u l, (a.toFun t).2 < 0)
    (hpost : ∀ t ∈ Set.Ioc h v, (a.toFun t).2 < 0)
    (hfar : Disjoint (horizontalBase (a.toFun l).1 (a.toFun h).1)
      (a.toFun '' Set.Icc (0:ℝ) u ∪ a.toFun '' Set.Icc v 1))
    (hR : 0 < R) :
    ∃ (J : ArcInterval) (b : ℝ → Point),
      0 < J.lo ∧ J.lo < l ∧ h < J.hi ∧ J.hi < 1 ∧
      Continuous b ∧ b J.lo = a.toFun J.lo ∧ b J.hi = a.toFun J.hi ∧
      Set.InjOn b (Set.Icc J.lo J.hi) ∧
      (∀ s ∈ Set.Icc J.lo J.hi, ∀ t ∈ Set.Icc (0:ℝ) 1,
        t ∉ Set.Icc J.lo J.hi → b s ≠ a.toFun t) ∧
      (∀ t ∈ Set.Icc J.lo J.hi,
        b t ∈ Metric.thickening R (horizontalBase (a.toFun l).1 (a.toFun h).1) ∧
        (b t).2 < 0) := by
  let x := (a.toFun l).1
  let y := (a.toFun h).1
  let A := horizontalBase x y
  let B := a.toFun '' Set.Icc (0:ℝ) u ∪ a.toFun '' Set.Icc v 1
  have hB : IsCompact B :=
    (isCompact_Icc.image a.continuous_toFun).union (isCompact_Icc.image a.continuous_toFun)
  obtain ⟨r,hr,hclear⟩ := compact_clearance_tube (horizontalBase_compact x y) hB.isClosed hfar
  have hxy : x ≠ y := by
    intro he
    have hpt : a.toFun l = a.toFun h := Prod.ext he (hl0.trans hh0.symm)
    exact hlh.ne (a.injective_on_unit ⟨hu.trans hul.le,(hlh.trans hhv).le.trans hv⟩
      ⟨hu.trans (hul.trans hlh).le,hhv.le.trans hv⟩ hpt)
  let ρ := min (min r R) (|x-y|/4)
  have hρ : 0 < ρ := lt_min (lt_min hr hR) (by have h := abs_pos.mpr (sub_ne_zero.mpr hxy); linarith)
  have hρr : ρ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hρR : ρ ≤ R := (min_le_left _ _).trans (min_le_right _ _)
  have hρxy : ρ ≤ |x-y|/4 := min_le_right _ _
  obtain ⟨εl,hεl,hcl⟩ := Metric.continuousAt_iff.mp a.continuous_toFun.continuousAt ρ hρ
  obtain ⟨εh,hεh,hch⟩ := Metric.continuousAt_iff.mp
    (a.continuous_toFun.continuousAt (x := h)) ρ hρ
  obtain ⟨dl,hdl,Hl⟩ := first_negative_level_near_end
    (fun t => (a.toFun t).2) a.continuous_toFun.snd u l εl hul hεl hl0 hpre
  obtain ⟨dh,hdh,Hh⟩ := last_negative_level_near_start
    (fun t => (a.toFun t).2) a.continuous_toFun.snd h v εh hhv hεh hh0 hpost
  let δ := min (min dl dh) ρ / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδl : δ < dl := by
    have hm := (min_le_left (min dl dh) ρ).trans (min_le_left dl dh)
    dsimp [δ] at hδ ⊢; linarith
  have hδh : δ < dh := by
    have hm := (min_le_left (min dl dh) ρ).trans (min_le_right dl dh)
    dsimp [δ] at hδ ⊢; linarith
  have hδρ : δ < ρ := by
    have hm := min_le_right (min dl dh) ρ
    dsimp [δ] at hδ ⊢; linarith
  obtain ⟨s,hs,hsnear,hsy,hsbelow⟩ := Hl δ hδ hδl
  obtain ⟨t,ht,htnear,hty,htbelow⟩ := Hh δ hδ hδh
  have hsl : |(a.toFun s).1 - x| < ρ := by
    have hh := hcl (x := s) (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]; linarith)
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hh
    exact hh.1
  have hth : |(a.toFun t).1 - y| < ρ := by
    have hh := hch (x := t) (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; exact htnear)
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hh
    exact hh.1
  let xs := (a.toFun s).1
  let xt := (a.toFun t).1
  have hne : xs ≠ xt := by
    intro he
    have hh : |x-y| ≤ |xs-x|+|xt-y| := by
      rw [show x-y = (x-xs)+(xt-y) by rw [he]; ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_sub_comm x xs])
    change |xs-x| < ρ at hsl
    change |xt-y| < ρ at hth
    linarith
  have hst : s < t := hs.2.trans (hlh.trans ht.1)
  let J : ArcInterval := ⟨s,t,hu.trans hs.1.le,hst,ht.2.le.trans hv⟩
  let q : ℝ → ℝ := fun w => (w-s)/(t-s)
  let b : ℝ → Point := fun w => ((1-q w)*xs+q w*xt,-δ)
  have hq (w : ℝ) (hw : w ∈ Set.Icc J.lo J.hi) : q w ∈ Set.Icc (0:ℝ) 1 := by
    change s ≤ w ∧ w ≤ t at hw
    have hd := sub_pos.mpr hst
    exact ⟨div_nonneg (sub_nonneg.mpr hw.1) hd.le,
      (div_le_iff₀ hd).mpr (by linarith [hw.2])⟩
  have hbcont : Continuous b := by dsimp [b,q]; fun_prop
  have hb0 : b J.lo = a.toFun J.lo := by
    change b s = a.toFun s
    apply Prod.ext
    · simp [b,q,xs]
    · exact hsy.symm
  have hb1 : b J.hi = a.toFun J.hi := by
    change b t = a.toFun t
    have hd : t-s ≠ 0 := sub_ne_zero.mpr hst.ne'
    apply Prod.ext
    · simp [b,q,xt,hd]
    · exact hty.symm
  have hbinj : Set.InjOn b (Set.Icc J.lo J.hi) := by
    intro w hw z hz he
    have h₁ := congrArg Prod.fst he
    change (1-q w)*xs+q w*xt = (1-q z)*xs+q z*xt at h₁
    have hprod : (q w-q z)*(xt-xs) = 0 := by linarith
    have hqeq : q w = q z := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hne.symm))
    dsimp [q] at hqeq
    have hd : t-s ≠ 0 := sub_ne_zero.mpr hst.ne'
    have hh := (div_left_inj₀ hd).mp hqeq
    linarith
  have hbnear (w : ℝ) (hw : w ∈ Set.Icc J.lo J.hi) :
      b w ∈ Metric.thickening ρ A := by
    let z := ((1-q w)*x+q w*y,(0:ℝ))
    have hz : z ∈ A := horizontalBase_interp_mem x y (q w) (hq w hw)
    apply Metric.mem_thickening_iff.mpr
    refine ⟨z,hz,?_⟩
    rw [Prod.dist_eq,max_lt_iff]
    constructor
    · change |((1-q w)*xs+q w*xt)-((1-q w)*x+q w*y)| < ρ
      have hq' := hq w hw
      have hnon := sub_nonneg.mpr hq'.2
      rw [show ((1-q w)*xs+q w*xt)-((1-q w)*x+q w*y) =
        (1-q w)*(xs-x)+q w*(xt-y) by ring]
      have h₁ := abs_add_le ((1-q w)*(xs-x)) (q w*(xt-y))
      rw [abs_mul,abs_mul,abs_of_nonneg hnon,abs_of_nonneg hq'.1] at h₁
      let M := max |xs-x| |xt-y|
      have hM : M < ρ := max_lt hsl hth
      have h₂ := mul_le_mul_of_nonneg_left (le_max_left |xs-x| |xt-y|) hnon
      have h₃ := mul_le_mul_of_nonneg_left (le_max_right |xs-x| |xt-y|) hq'.1
      have hsum : (1-q w)*|xs-x|+q w*|xt-y| ≤ M := by
        calc
          _ ≤ (1-q w)*M+q w*M := add_le_add h₂ h₃
          _ = M := by ring
      exact (h₁.trans hsum).trans_lt hM
    · change |-δ-0| < ρ
      simpa [abs_of_pos hδ] using hδρ
  have hbsep (w : ℝ) (hw : w ∈ Set.Icc J.lo J.hi) (z : ℝ)
      (hz : z ∈ Set.Icc (0:ℝ) 1) (hout : z ∉ Set.Icc J.lo J.hi) :
      b w ≠ a.toFun z := by
    intro he
    have hyz : (a.toFun z).2 = -δ := (congrArg Prod.snd he).symm
    by_cases hzfar : z ≤ u ∨ v ≤ z
    · have hmem : a.toFun z ∈ B := by
        rcases hzfar with hh | hh
        · exact Or.inl ⟨z,⟨hz.1,hh⟩,rfl⟩
        · exact Or.inr ⟨z,⟨hh,hz.2⟩,rfl⟩
      exact (Set.disjoint_left.mp hclear) (thickening_subset_of_radius_le hρr (hbnear w hw)) (he.symm ▸ hmem)
    have hnot : ¬ (s ≤ z ∧ z ≤ t) := hout
    push Not at hzfar
    by_cases hzs : z < s
    · have hh := hsbelow z ⟨hzfar.1.le,hzs⟩
      linarith
    · have hzt : t < z := by by_contra! hn; exact hnot ⟨le_of_not_gt hzs,hn⟩
      have hh := htbelow z ⟨hzt,hzfar.2.le⟩
      linarith
  refine ⟨J,b,hu.trans_lt hs.1,hs.2,ht.1,ht.2.trans_le hv,hbcont,hb0,hb1,hbinj,hbsep,?_⟩
  intro w hw
  exact ⟨thickening_subset_of_radius_le hρR (hbnear w hw),by change -δ < 0; linarith⟩


/-- An actual horizontal shortcut with finite cut-hit complexity.
The connector and both seams are constructed by the preceding theorem,
not supplied as hypotheses. -/
theorem Drawing.horizontal_lune_redrawing {V : Type*} [LinearOrder V] [Fintype V]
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
      ∃ hfin' : ∀ f : Edge G, ((D'.curve f).cutHitParams C).Finite,
        (∑ f : Edge G, (hfin' f).toFinset.card) <
          ∑ f : Edge G, (hfin f).toFinset.card := by
  obtain ⟨J,b,hJ0,hJl,hJh,hJ1,hc,hlo,hhi,hi,hsep,hnear⟩ :=
    (D.curve e).exists_horizontal_shortcut u l h v R hu hul hlh hhv hv
      hl0 hh0 hpre hpost hfar hR
  exact D.safe_splice_decreases_cuts e J C _ b hJ0 hJ1 hc hlo hhi hi hsep hsafe
    (fun t ht => (hnear t ht).1)
    (fun t ht => hcut _ (hnear t ht).1 (hnear t ht).2)
    ⟨l,⟨hJl.le,(hlh.trans hJh).le⟩,
      ⟨hu.trans_lt hul,(hlh.trans hhv).trans_le hv⟩,hold⟩ hfin

end PSS.Topology
