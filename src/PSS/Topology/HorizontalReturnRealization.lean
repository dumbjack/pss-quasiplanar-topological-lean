module

public import PSS.Topology.HalfplaneLuneRegion

@[expose] public section
open unitInterval
noncomputable section
namespace PSS.Topology

def Arc.intervalPath (a : Arc) (J : ArcInterval) :
    Path (a.toFun J.lo) (a.toFun J.hi) where
  toContinuousMap := ⟨fun t => a.toFun (J.param t.val),
    a.continuous_toFun.comp (J.continuous_param.comp continuous_subtype_val)⟩
  source' := by change a.toFun (J.param 0) = _; rw [J.param_zero]
  target' := by change a.toFun (J.param 1) = _; rw [J.param_one]

theorem Arc.intervalPath_range (a : Arc) (J : ArcInterval) :
    Set.range (a.intervalPath J) = a.toFun '' Set.Icc J.lo J.hi := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨J.param t.val,J.param_mem_interval t.property,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨s,hs,he⟩ := J.param_surjOn ht
    exact ⟨⟨s,hs⟩,by change a.toFun (J.param s) = _; rw [he]⟩

theorem path_symm_range_eq {x y : Point} (γ : Path x y) :
    Set.range γ.symm = Set.range γ := by
  ext p
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨σ t,by simpa only [Path.symm_apply,Function.comp_apply] using ht⟩
  · rintro ⟨t,ht⟩
    exact ⟨σ t,by simpa only [Path.symm_apply,Function.comp_apply,unitInterval.symm_symm] using ht⟩

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G}

/-- Positive-side approach to every interior side hit. Genuine transverse
crossings have this property; its derivation from a normalized drawing
is a separate obligation. -/
def HorizontalTransverse (D : Drawing G) (a b : ℝ) : Prop :=
  ∀ (e : Edge G) (t : ℝ), IsInteriorParam t →
    (D.curve e).toFun t ∈ horizontalBase a b →
    ∀ ε > 0, ∃ s ∈ Set.Icc (0:ℝ) 1,
      dist ((D.curve e).toFun s) ((D.curve e).toFun t) < ε ∧
      0 < ((D.curve e).toFun s).2

namespace SideReturn

theorem exists_sorted_wall {a b c h : ℝ}
    (R : SideReturn D (horizontalBase a b) (horizontalTriangle a b c h))
    (hh : 0 < h)
    (hend : ∀ e : Edge G, ∀ t : ℝ, IsInteriorParam t →
      (D.curve e).toFun t ∈ horizontalBase a b →
      a < ((D.curve e).toFun t).1 ∧ ((D.curve e).toFun t).1 < b) :
    let l := R.leftCoord Prod.fst
    let r := R.rightCoord Prod.fst
    a < l ∧ l < r ∧ r < b ∧
    ∃ γ : Path (l,(0:ℝ)) (r,(0:ℝ)),
      Set.range γ = R.wall ∧
      ∀ t : I, γ t ∈ upperClosed ∧
        h*a < h*(γ t).1-(c-a)*(γ t).2 ∧
        h*(γ t).1-(c-b)*(γ t).2 < h*b := by
  let A := D.curve R.edge
  let x := (A.toFun R.J.lo).1
  let y := (A.toFun R.J.hi).1
  have hx0 : (A.toFun R.J.lo).2 = 0 := R.lo_mem.2
  have hy0 : (A.toFun R.J.hi).2 = 0 := R.hi_mem.2
  have hx := hend R.edge R.J.lo ⟨R.lo_interior,R.J.lo_lt_hi.trans R.hi_interior⟩ R.lo_mem
  have hy := hend R.edge R.J.hi ⟨R.lo_interior.trans R.J.lo_lt_hi,R.hi_interior⟩ R.hi_mem
  have hne : x ≠ y := by
    intro he
    exact R.J.lo_lt_hi.ne (A.injective_on_unit
      ⟨R.J.lo_nonneg,R.J.lo_lt_hi.le.trans R.J.hi_le_one⟩
      ⟨R.J.lo_nonneg.trans R.J.lo_lt_hi.le,R.J.hi_le_one⟩
      (Prod.ext he (hx0.trans hy0.symm)))
  let γ := A.intervalPath R.J
  have hrange : Set.range γ = R.wall := A.intervalPath_range R.J
  have hA : A.toFun R.J.lo = (x,0) := Prod.ext rfl hx0
  have hB : A.toFun R.J.hi = (y,0) := Prod.ext rfl hy0
  have hwall (p : Point) (hp : p ∈ R.wall) :
      p ∈ upperClosed ∧ h*a < h*p.1-(c-a)*p.2 ∧
        h*p.1-(c-b)*p.2 < h*b := by
    obtain ⟨t,ht,rfl⟩ := hp
    rcases eq_or_lt_of_le ht.1 with he | he
    · rw [← he]
      refine ⟨by change 0 ≤ (A.toFun R.J.lo).2; rw [hx0],?_,?_⟩
      · rw [hx0,mul_zero,sub_zero]; exact mul_lt_mul_of_pos_left hx.1 hh
      · rw [hx0,mul_zero,sub_zero]; exact mul_lt_mul_of_pos_left hx.2 hh
    rcases eq_or_lt_of_le ht.2 with he' | he'
    · rw [he']
      refine ⟨by change 0 ≤ (A.toFun R.J.hi).2; rw [hy0],?_,?_⟩
      · rw [hy0,mul_zero,sub_zero]; exact mul_lt_mul_of_pos_left hy.1 hh
      · rw [hy0,mul_zero,sub_zero]; exact mul_lt_mul_of_pos_left hy.2 hh
    have hi := R.inside t ⟨he,he'⟩
    exact ⟨hi.1.le,hi.2⟩
  change a < min x y ∧ min x y < max x y ∧ max x y < b ∧
    ∃ γ : Path (min x y,(0:ℝ)) (max x y,(0:ℝ)),
      Set.range γ = R.wall ∧ _
  refine ⟨lt_min hx.1 hy.1,?_,max_lt hx.2 hy.2,?_⟩
  · rcases lt_or_gt_of_ne hne with he | he
    · rwa [min_eq_left he.le,max_eq_right he.le]
    · rwa [min_eq_right he.le,max_eq_left he.le]
  · rcases le_total x y with he | he
    · let g : Path (R.leftCoord Prod.fst,(0:ℝ)) (R.rightCoord Prod.fst,(0:ℝ)) :=
        γ.cast (by change (min x y,(0:ℝ)) = _; rw [min_eq_left he,← hA])
          (by change (max x y,(0:ℝ)) = _; rw [max_eq_right he,← hB])
      have hg : Set.range g = R.wall := by
        dsimp only [g]; rw [Path.cast_coe]; exact hrange
      exact ⟨g,hg,fun t => hwall _ (hg ▸ Set.mem_range_self t)⟩
    · let g : Path (R.leftCoord Prod.fst,(0:ℝ)) (R.rightCoord Prod.fst,(0:ℝ)) :=
        γ.symm.cast (by change (min x y,(0:ℝ)) = _; rw [min_eq_right he,← hB])
          (by change (max x y,(0:ℝ)) = _; rw [max_eq_left he,← hA])
      have hg : Set.range g = R.wall := by
        dsimp only [g]; rw [Path.cast_coe,path_symm_range_eq]; exact hrange
      exact ⟨g,hg,fun t => hwall _ (hg ▸ Set.mem_range_self t)⟩


/-- Realize the abstract region used by G4 in an actual horizontal
triangle, including entry of each noncrossing edge at an interior
transverse base hit. -/
theorem exists_horizontal_lune_region {a b c h : ℝ}
    (R : SideReturn D (horizontalBase a b) (horizontalTriangle a b c h))
    (hh : 0 < h)
    (hend : ∀ e : Edge G, ∀ t : ℝ, IsInteriorParam t →
      (D.curve e).toFun t ∈ horizontalBase a b →
      a < ((D.curve e).toFun t).1 ∧ ((D.curve e).toFun t).1 < b)
    (hvside : ∀ v, D.vertexPoint v ∉ horizontalBase a b)
    (hvT : ∀ v, D.vertexPoint v ∉ horizontalTriangle a b c h)
    (htrans : HorizontalTransverse D a b) :
    ∃ U : Set Point, IsOpen U ∧ U ⊆ horizontalTriangle a b c h ∧
      frontier U ⊆ R.base Prod.fst ∪ R.wall ∧
      (∀ v, D.vertexPoint v ∉ R.base Prod.fst) ∧
      (∀ v, D.vertexPoint v ∉ U) ∧
      (∀ f : Edge G, f ≠ R.edge → ¬ D.Crosses R.edge f →
        ¬ Disjoint (D.curve f).closedTrace (R.base Prod.fst) →
        ¬ Disjoint (D.curve f).closedTrace U) := by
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
  have hfront := halfplaneLune_frontier γ (fun t => (hwall t).1) hlr
  have hvertex (v : V) : D.vertexPoint v ∉ R.base Prod.fst :=
    fun hv => hvside v hv.1
  refine ⟨U,hU,hUT,?_,hvertex,fun v hv => hvT v (hUT hv),?_⟩
  · rw [hb,← hγ]; exact hfront
  intro f hf hn hcontact hdis
  rw [Set.disjoint_left] at hcontact
  push Not at hcontact
  obtain ⟨p,hp,hpB⟩ := hcontact
  obtain ⟨t,ht,he⟩ := hp
  subst p
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by
    intro he; have h' := hpB; rw [← he] at h'
    change (D.curve f).start ∈ R.base Prod.fst at h'
    rw [D.curve_start f] at h'
    exact hvertex f.source h')
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by
    intro he; have h' := hpB; rw [he] at h'
    change (D.curve f).finish ∈ R.base Prod.fst at h'
    rw [D.curve_finish f] at h'
    exact hvertex f.target h')
  have hcoord : Set.InjOn (Prod.fst : Point → ℝ) (horizontalBase a b) := by
    intro x hx y hy he
    exact Prod.ext he (hx.2.trans hy.2.symm)
  have hnotW := R.avoids_wall_of_nonCrossing f hf hn t ht
  have hstrict := R.strict_coords_of_base_not_wall Prod.fst hcoord hpB hnotW
  have hy : ((D.curve f).toFun t).2 = 0 := hpB.1.2
  have hpoint : (D.curve f).toFun t = (((D.curve f).toFun t).1,0) := Prod.ext rfl hy
  have hnotW' : (((D.curve f).toFun t).1,(0:ℝ)) ∉ Set.range γ := by
    rw [← hpoint,hγ]; exact hnotW
  obtain ⟨ε,hε,hentry⟩ := halfplaneLune_entry hW hstrict.1 hstrict.2 hnotW'
  obtain ⟨s,hs,hd,hpos⟩ := htrans f t ⟨ht0,ht1⟩ hpB.1 ε hε
  have hball : (D.curve f).toFun s ∈ Metric.ball (((D.curve f).toFun t).1,0) ε := by
    rw [← hpoint]; exact hd
  exact (Set.disjoint_left.mp hdis) ⟨s,hs,rfl⟩ (hentry _ hball hpos)


theorem exists_horizontal_minimum_safe_base {a b c h : ℝ}
    (D : Drawing G)
    (hh : 0 < h)
    (hend : ∀ e : Edge G, ∀ t : ℝ, IsInteriorParam t →
      (D.curve e).toFun t ∈ horizontalBase a b →
      a < ((D.curve e).toFun t).1 ∧ ((D.curve e).toFun t).1 < b)
    (hvside : ∀ v, D.vertexPoint v ∉ horizontalBase a b)
    (hvT : ∀ v, D.vertexPoint v ∉ horizontalTriangle a b c h)
    (htrans : HorizontalTransverse D a b)
    (hfin : ∀ e : Edge G, ((D.curve e).cutHitParams (horizontalBase a b)).Finite)
    (hex : Nonempty (SideReturn D (horizontalBase a b) (horizontalTriangle a b c h))) :
    ∃ R : SideReturn D (horizontalBase a b) (horizontalTriangle a b c h),
      ∃ ρ : ℝ, 0 < ρ ∧ Disjoint (Metric.thickening ρ (R.base Prod.fst))
        (D.nonCrossingObstacles R.edge) := by
  apply SideReturn.exists_minimum_safe_tube Prod.fst continuous_fst
    (by intro x hx y hy he; exact Prod.ext he (hx.2.trans hy.2.symm))
    (horizontalBase_compact a b) hfin hex
  intro R
  exact R.exists_horizontal_lune_region hh hend hvside hvT htrans

end SideReturn
end PSS.Topology
