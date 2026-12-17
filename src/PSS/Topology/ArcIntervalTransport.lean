module

public import PSS.Topology.DiskCrosscut
public import PSS.Topology.CrossingOrders

@[expose] public section
open unitInterval
noncomputable section
namespace PSS.Topology

/-- A nondegenerate closed subinterval of the original arc parameter interval. -/
structure ArcInterval where
  lo : ℝ
  hi : ℝ
  lo_nonneg : 0 ≤ lo
  lo_lt_hi : lo < hi
  hi_le_one : hi ≤ 1

namespace ArcInterval

def param (J : ArcInterval) (t : ℝ) : ℝ := J.lo + (J.hi - J.lo) * t

theorem param_zero (J : ArcInterval) : J.param 0 = J.lo := by simp [param]
theorem param_one (J : ArcInterval) : J.param 1 = J.hi := by simp [param]

theorem param_strictMono (J : ArcInterval) : StrictMono J.param := by
  intro s t h
  unfold param
  have h' := mul_lt_mul_of_pos_left h (sub_pos.mpr J.lo_lt_hi)
  linarith

theorem param_mem_interval (J : ArcInterval) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    J.param t ∈ Set.Icc J.lo J.hi := by
  refine ⟨?_,?_⟩
  · simpa only [param_zero] using J.param_strictMono.monotone ht.1
  · simpa only [param_one] using J.param_strictMono.monotone ht.2

theorem param_mem_unit (J : ArcInterval) {t : ℝ} (ht : IsArcParam t) :
    IsArcParam (J.param t) := by
  have h := J.param_mem_interval ht
  exact ⟨J.lo_nonneg.trans h.1,h.2.trans J.hi_le_one⟩

theorem param_mem_interior (J : ArcInterval) {t : ℝ} (ht : IsInteriorParam t) :
    IsInteriorParam (J.param t) := by
  have h₀ := J.param_strictMono ht.1
  have h₁ := J.param_strictMono ht.2
  rw [J.param_zero] at h₀
  rw [J.param_one] at h₁
  exact ⟨lt_of_le_of_lt J.lo_nonneg h₀,lt_of_lt_of_le h₁ J.hi_le_one⟩

theorem continuous_param (J : ArcInterval) : Continuous J.param := by
  unfold param
  fun_prop

theorem param_surjOn (J : ArcInterval) :
    Set.SurjOn J.param (Set.Icc (0:ℝ) 1) (Set.Icc J.lo J.hi) := by
  intro y hy
  have hd : 0 < J.hi-J.lo := sub_pos.mpr J.lo_lt_hi
  let t := (y-J.lo)/(J.hi-J.lo)
  have ht : t ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hy.1) hd.le,
    (div_le_iff₀ hd).mpr (by linarith [hy.2])⟩
  refine ⟨t,ht,?_⟩
  dsimp [param,t]
  field_simp [ne_of_gt hd]
  <;> ring

end ArcInterval

def Arc.restrictInterval (a : Arc) (J : ArcInterval) : Arc where
  toFun := a.toFun ∘ J.param
  continuous_toFun := a.continuous_toFun.comp J.continuous_param
  injective_on_unit := by
    intro s hs t ht he
    exact J.param_strictMono.injective
      (a.injective_on_unit (J.param_mem_unit hs) (J.param_mem_unit ht) he)

@[simp] theorem Arc.restrictInterval_apply (a : Arc) (J : ArcInterval) (t : ℝ) :
    (a.restrictInterval J).toFun t = a.toFun (J.param t) := rfl

@[simp] theorem Arc.restrictInterval_start (a : Arc) (J : ArcInterval) :
    (a.restrictInterval J).start = a.toFun J.lo := by simp [Arc.start,J.param_zero]

@[simp] theorem Arc.restrictInterval_finish (a : Arc) (J : ArcInterval) :
    (a.restrictInterval J).finish = a.toFun J.hi := by simp [Arc.finish,J.param_one]

theorem Arc.restrictInterval_trace (a : Arc) (J : ArcInterval) :
    (a.restrictInterval J).toFun '' Set.Icc (0:ℝ) 1 =
    a.toFun '' Set.Icc J.lo J.hi := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨J.param t,J.param_mem_interval ht,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨s,hs,he⟩ := J.param_surjOn ht
    exact ⟨s,hs,by simp [he]⟩

theorem interiorMeet_of_restricted {a b : Arc} (J K : ArcInterval)
    (h : InteriorMeet (a.restrictInterval J) (b.restrictInterval K)) :
    InteriorMeet a b := by
  obtain ⟨s,t,hs,ht,he⟩ := h
  exact ⟨J.param s,K.param t,J.param_mem_interior hs,K.param_mem_interior ht,he⟩

theorem Drawing.crosses_of_restricted {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (D : Drawing G) {e f : Edge G} (hne : e ≠ f)
    (J K : ArcInterval)
    (h : InteriorMeet ((D.curve e).restrictInterval J) ((D.curve f).restrictInterval K)) :
    D.Crosses e f := ⟨hne,interiorMeet_of_restricted J K h⟩

/-- Disjoint parameter interiors of a simple arc cannot meet. -/
theorem no_interiorMeet_of_disjoint_intervals (a : Arc) (J K : ArcInterval)
    (hJK : J.hi ≤ K.lo) :
    ¬ InteriorMeet (a.restrictInterval J) (a.restrictInterval K) := by
  rintro ⟨s,t,hs,ht,he⟩
  have eq := a.injective_on_unit (J.param_mem_unit (interiorParam_mem hs))
    (K.param_mem_unit (interiorParam_mem ht)) he
  have h₁ := J.param_strictMono hs.2
  have h₂ := K.param_strictMono ht.1
  rw [J.param_one] at h₁
  rw [K.param_zero] at h₂
  linarith


/-- Local crosscut data on genuine restricted edge arcs in a common
coordinate chart. All geometry is explicit; no crossing conclusion is a field. -/
structure LocalDiskCrosscutPair (a b : Arc) where
  J : ArcInterval
  K : ArcInterval
  chart : Point → ℂ
  chart_continuous : Continuous chart
  chart_inj : Set.InjOn chart
    (a.toFun '' Set.Icc J.lo J.hi ∪ b.toFun '' Set.Icc K.lo K.hi)
  α : ℝ
  β : ℝ
  γ : ℝ
  δ : ℝ
  hab : α < β
  hbc : β < γ
  hcd : γ < δ
  hda : δ < α + 2*Real.pi
  ha0 : chart (a.toFun J.lo) = (Circle.exp α : ℂ)
  ha1 : chart (a.toFun J.hi) = (Circle.exp γ : ℂ)
  hb0 : chart (b.toFun K.lo) = (Circle.exp β : ℂ)
  hb1 : chart (b.toFun K.hi) = (Circle.exp δ : ℂ)
  haDisk : ∀ s ∈ Set.Icc J.lo J.hi, ‖chart (a.toFun s)‖ ≤ 1
  hbDisk : ∀ t ∈ Set.Icc K.lo K.hi, ‖chart (b.toFun t)‖ ≤ 1
  haInterior : ∀ s ∈ Set.Ioo J.lo J.hi, ‖chart (a.toFun s)‖ < 1
  hbInterior : ∀ t ∈ Set.Ioo K.lo K.hi, ‖chart (b.toFun t)‖ < 1

theorem LocalDiskCrosscutPair.interiorMeet {a b : Arc}
    (P : LocalDiskCrosscutPair a b) : InteriorMeet a b := by
  apply interiorMeet_of_restricted P.J P.K
  apply arc_disk_chart_interiorMeet
    (a.restrictInterval P.J) (b.restrictInterval P.K)
    P.chart P.chart_continuous
  · rw [Arc.restrictInterval_trace,Arc.restrictInterval_trace]
    exact P.chart_inj
  · exact P.hab
  · exact P.hbc
  · exact P.hcd
  · exact P.hda
  · simpa only [Arc.restrictInterval_start] using P.ha0
  · simpa only [Arc.restrictInterval_finish] using P.ha1
  · simpa only [Arc.restrictInterval_start] using P.hb0
  · simpa only [Arc.restrictInterval_finish] using P.hb1
  · intro s hs
    exact P.haDisk _ (P.J.param_mem_interval hs)
  · intro t ht
    exact P.hbDisk _ (P.K.param_mem_interval ht)
  · intro s h₀ h₁
    have h := P.J.param_strictMono h₀
    have h' := P.J.param_strictMono h₁
    rw [P.J.param_zero] at h
    rw [P.J.param_one] at h'
    exact P.haInterior _ ⟨h,h'⟩
  · intro t h₀ h₁
    have h := P.K.param_strictMono h₀
    have h' := P.K.param_strictMono h₁
    rw [P.K.param_zero] at h
    rw [P.K.param_one] at h'
    exact P.hbInterior _ ⟨h,h'⟩

theorem Drawing.crosses_of_localDiskCrosscutPair {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (D : Drawing G) {e f : Edge G} (hne : e ≠ f)
    (P : LocalDiskCrosscutPair (D.curve e) (D.curve f)) :
    D.Crosses e f := ⟨hne,P.interiorMeet⟩

end PSS.Topology
