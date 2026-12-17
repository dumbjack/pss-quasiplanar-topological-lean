module

public import PSS.Topology.TransverseReturnTails

@[expose] public section
open unitInterval
noncomputable section
namespace PSS.Topology
variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G}

namespace SideReturn

/-- The minimum return's base is missed by any closed parameter window
whose trace avoids its wall and whose endpoints avoid the base and lune.
This also applies to distant retained pieces of the very same edge. -/
theorem minimum_base_disjoint_window
    {a b c h : ℝ}
    (R : SideReturn D (horizontalBase a b) (horizontalTriangle a b c h))
    (hh : 0 < h)
    (hend : ∀ e : Edge G, ∀ t : ℝ, IsInteriorParam t →
      (D.curve e).toFun t ∈ horizontalBase a b →
      a < ((D.curve e).toFun t).1 ∧ ((D.curve e).toFun t).1 < b)
    (htrans : D.StrongHorizontalTransverse a b)
    (C : Finset ℝ)
    (hC : ∀ P : SideReturn D (horizontalBase a b) (horizontalTriangle a b c h),
      ((D.curve P.edge).toFun P.J.lo).1 ∈ C ∧
      ((D.curve P.edge).toFun P.J.hi).1 ∈ C)
    (hmin : ∀ P : SideReturn D (horizontalBase a b) (horizontalTriangle a b c h),
      R.weight Prod.fst C ≤ P.weight Prod.fst C)
    (f : Edge G) (u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ 1)
    (hwallAvoid : Disjoint (R.wall) ((D.curve f).toFun '' Set.Icc u v))
    (huB : (D.curve f).toFun u ∉ R.base Prod.fst)
    (hvB : (D.curve f).toFun v ∉ R.base Prod.fst)
    (huT : (D.curve f).toFun u ∉ horizontalTriangle a b c h)
    (hvT : (D.curve f).toFun v ∉ horizontalTriangle a b c h) :
    Disjoint (R.base Prod.fst) ((D.curve f).toFun '' Set.Icc u v) := by
  obtain ⟨hal,hlr,hrb,γ,hγ,hwall⟩ := R.exists_sorted_wall hh hend
  let l := R.leftCoord Prod.fst
  let r := R.rightCoord Prod.fst
  let U := halfplaneLune (Set.range γ) l r
  have hab : a ≤ b := (hal.trans (hlr.trans hrb)).le
  have hb : R.base Prod.fst = horizontalBase l r := by
    ext z
    change ((z.1 ∈ Set.Icc (min a b) (max a b) ∧ z.2 = 0) ∧
      z.1 ∈ Set.Icc l r) ↔ (z.1 ∈ Set.Icc (min l r) (max l r) ∧ z.2 = 0)
    rw [min_eq_left hab,max_eq_right hab,min_eq_left hlr.le,max_eq_right hlr.le]
    constructor
    · intro hz; exact ⟨hz.2,hz.1.2⟩
    · intro hz; exact ⟨⟨⟨hal.le.trans hz.1.1,hz.1.2.trans hrb.le⟩,hz.2⟩,hz.1⟩
  have hW : IsClosed (Set.range γ) := (isCompact_range γ.continuous).isClosed
  have hU := halfplaneLune_open hW l r
  have hUT := halfplaneLune_subset_triangle hal hrb hlr hh γ hwall
  have hfront : frontier U ⊆ R.base Prod.fst ∪ R.wall := by
    rw [hb,← hγ]
    exact halfplaneLune_frontier γ (fun t => (hwall t).1) hlr
  have hc : Set.InjOn (Prod.fst : Point → ℝ) (horizontalBase a b) := by
    intro x hx y hy he
    exact Prod.ext he (hx.2.trans hy.2.symm)
  let A := D.curve f
  have havoid (t : ℝ) (ht : t ∈ Set.Icc u v) : A.toFun t ∉ R.wall :=
    fun hw => (Set.disjoint_left.mp hwallAvoid) hw ⟨t,ht,rfl⟩
  apply Set.disjoint_left.mpr
  rintro x hx ⟨t,ht,rfl⟩
  have hut : u < t := lt_of_le_of_ne ht.1 (fun he => huB (he ▸ hx))
  have htv : t < v := lt_of_le_of_ne ht.2 (fun he => hvB (he ▸ hx))
  have hstrict := R.strict_coords_of_base_not_wall Prod.fst hc hx (havoid t ht)
  have hp : A.toFun t = ((A.toFun t).1,(0:ℝ)) := Prod.ext rfl hx.1.2
  have hnW : ((A.toFun t).1,(0:ℝ)) ∉ Set.range γ := by
    rw [← hp,hγ]; exact havoid t ht
  obtain ⟨ε,hε,hentry⟩ := halfplaneLune_entry hW hstrict.1 hstrict.2 hnW
  have htr := htrans f t ⟨hu.trans_lt hut,htv.trans_le hv⟩ hx.1
  obtain ⟨s,hs,hd,hpos⟩ := A.positive_near_transverse t htr u v hut htv ε hε
  have hball : A.toFun s ∈ Metric.ball ((A.toFun t).1,0) ε := by
    rw [← hp]; exact hd
  have hsU : A.toFun s ∈ U := hentry _ hball hpos
  obtain ⟨i,j,hi,his,hsj,hj,hiF,hjF,hm⟩ := exists_frontier_excursion_on A.toFun
    A.continuous_toFun U hU u s v hs (fun hz => huT (hUT hz))
    (fun hz => hvT (hUT hz)) hsU
  have hiB := (hfront hiF).resolve_right (havoid i ⟨hi,(his.trans hsj).le.trans hj⟩)
  have hjB := (hfront hjF).resolve_right (havoid j ⟨hi.trans (his.trans hsj).le,hj⟩)
  have hiu : u < i := lt_of_le_of_ne hi (fun he => huB (he ▸ hiB))
  have hjv : j < v := lt_of_le_of_ne hj (fun he => hvB (he ▸ hjB))
  have hiS := R.strict_coords_of_base_not_wall Prod.fst hc hiB
    (havoid i ⟨hi,(his.trans hsj).le.trans hj⟩)
  have hjS := R.strict_coords_of_base_not_wall Prod.fst hc hjB
    (havoid j ⟨hi.trans (his.trans hsj).le,hj⟩)
  let J : ArcInterval := ⟨i,j,hu.trans hi,his.trans hsj,hj.trans hv⟩
  let P : SideReturn D (horizontalBase a b) (horizontalTriangle a b c h) :=
    ⟨f,J,hu.trans_lt hiu,hjv.trans_le hv,hiB.1,hjB.1,fun x hx => hUT (hm x hx)⟩
  have hL : R.leftCoord Prod.fst < P.leftCoord Prod.fst := lt_min hiS.1 hjS.1
  have hR : P.rightCoord Prod.fst < R.rightCoord Prod.fst := max_lt hiS.2 hjS.2
  exact (not_lt_of_ge (hmin P)) (R.weight_lt_of_strict_inner P Prod.fst C hC hL hR)


/-- A minimum return in a horizontal triangle can actually be removed,
preserving the graph's crossing-pair subset and decreasing the total
finite cut count. The cut system is a closed remainder plus the side,
and the remainder misses its relative interior. -/
theorem horizontal_return_improvement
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
  exact D.horizontal_lune_redrawing R.edge u l r v d K hu.le hul R.J.lo_lt_hi hrv hv.le
    R.lo_mem.2 R.hi_mem.2 hpre hpost hfar hd hsafe' hcut
    (hK.symm ▸ Or.inl R.lo_mem) hfin

end SideReturn
end PSS.Topology
