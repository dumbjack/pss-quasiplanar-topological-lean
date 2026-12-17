module

public import PSS.Topology.XMonotoneRecovery
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section
namespace PSS.Topology

/-- Strictly increasing horizontal coordinates identify an arc parameter
interval homeomorphically with its horizontal extent. -/
def arcXHomeomorph (a : Arc) (l r : ℝ)
    (hm : StrictMonoOn (fun t => (a.toFun t).1) (Set.Icc 0 1))
    (hl : (a.toFun 0).1 = l) (hr : (a.toFun 1).1 = r) :
    Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc l r := by
  let x : ℝ → ℝ := fun t => (a.toFun t).1
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hmap : ∀ t : Set.Icc (0 : ℝ) 1, x t.val ∈ Set.Icc l r := by
    intro t
    constructor
    · simpa [x, hl] using hm.monotoneOn h0 t.property t.property.1
    · simpa [x, hr] using hm.monotoneOn t.property h1 t.property.2
  let f : Set.Icc (0 : ℝ) 1 → Set.Icc l r := fun t => ⟨x t.val, hmap t⟩
  have hcont : Continuous x := continuous_fst.comp a.continuous_toFun
  have hf : Function.Bijective f := by
    constructor
    · intro s t heq
      apply Subtype.ext
      exact hm.injOn s.property t.property (congrArg Subtype.val heq)
    · intro y
      have hy : y.val ∈ Set.Icc (x 0) (x 1) := by
        simpa [x, hl, hr] using y.property
      obtain ⟨t, ht, hty⟩ := (intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn) hy
      exact ⟨⟨t, ht⟩, Subtype.ext hty⟩
  let e := Equiv.ofBijective f hf
  have hc : Continuous e := by
    change Continuous f
    exact (hcont.comp continuous_subtype_val).subtype_mk hmap
  exact hc.homeoOfEquivCompactToT2

/-- The inverse horizontal-coordinate map at an interior horizontal point
is an interior arc parameter. -/
theorem arcXHomeomorph_symm_interior (a : Arc) (l r : ℝ)
    (hm : StrictMonoOn (fun t => (a.toFun t).1) (Set.Icc 0 1))
    (hl : (a.toFun 0).1 = l) (hr : (a.toFun 1).1 = r)
    (z : Set.Icc l r) (hzl : l < z.val) (hzr : z.val < r) :
    IsInteriorParam ((arcXHomeomorph a l r hm hl hr).symm z).val := by
  let E := arcXHomeomorph a l r hm hl hr
  let t := E.symm z
  have hx : (a.toFun t.val).1 = z.val := congrArg Subtype.val (E.apply_symm_apply z)
  have ht0 : t.val ≠ 0 := by
    intro ht
    rw [ht, hl] at hx
    exact (ne_of_lt hzl) hx
  have ht1 : t.val ≠ 1 := by
    intro ht
    rw [ht, hr] at hx
    exact (ne_of_gt hzr) hx
  exact ⟨lt_of_le_of_ne t.property.1 (Ne.symm ht0), lt_of_le_of_ne t.property.2 ht1⟩


/-- A common horizontal coordinate in the closed strip, extended continuously
to all real inputs by clamping. -/
def stripClamp (l r : ℝ) (h : l ≤ r) (z : ℝ) : Set.Icc l r :=
  ⟨max l (min r z), le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem continuous_stripClamp (l r : ℝ) (h : l ≤ r) :
    Continuous (stripClamp l r h) := by
  exact (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

theorem stripClamp_eq (l r : ℝ) (h : l ≤ r) (z : Set.Icc l r) :
    stripClamp l r h z.val = z := by
  apply Subtype.ext
  change max l (min r z.val) = z.val
  rw [min_eq_right z.property.2, max_eq_right z.property.1]

/-- The inverse coordinate at either endpoint is the corresponding original
endpoint, independently of the arc's speed. -/
theorem arcXHomeomorph_endpoint_left (a : Arc) (l r : ℝ)
    (hm : StrictMonoOn (fun t => (a.toFun t).1) (Set.Icc 0 1))
    (hl : (a.toFun 0).1 = l) (hr : (a.toFun 1).1 = r)
    (h : l ≤ r) :
    ((arcXHomeomorph a l r hm hl hr).symm ⟨l, le_rfl, h⟩).val = 0 := by
  let E := arcXHomeomorph a l r hm hl hr
  let z : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  have hz : E z = (⟨l, le_rfl, h⟩ : Set.Icc l r) := Subtype.ext hl
  have he := congrArg E.symm hz
  rw [E.symm_apply_apply] at he
  exact (congrArg Subtype.val he).symm

theorem arcXHomeomorph_endpoint_right (a : Arc) (l r : ℝ)
    (hm : StrictMonoOn (fun t => (a.toFun t).1) (Set.Icc 0 1))
    (hl : (a.toFun 0).1 = l) (hr : (a.toFun 1).1 = r)
    (h : l ≤ r) :
    ((arcXHomeomorph a l r hm hl hr).symm ⟨r, h, le_rfl⟩).val = 1 := by
  let E := arcXHomeomorph a l r hm hl hr
  let z : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hz : E z = (⟨r, h, le_rfl⟩ : Set.Icc l r) := Subtype.ext hr
  have he := congrArg E.symm hz
  rw [E.symm_apply_apply] at he
  exact (congrArg Subtype.val he).symm

/-- Two arcs spanning the same horizontal strip and strictly increasing in
horizontal coordinate intersect in their interiors if their endpoint
vertical orders are reversed. Their parameterizations may be independent. -/
theorem crosses_of_strictMono_horizontal
    {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    (D : Drawing G) (e f : Edge G) (hne : e ≠ f)
    (l r : ℝ) (hlr : l < r)
    (hme : StrictMonoOn (fun t => ((D.curve e).toFun t).1) (Set.Icc 0 1))
    (hmf : StrictMonoOn (fun t => ((D.curve f).toFun t).1) (Set.Icc 0 1))
    (hel : ((D.curve e).toFun 0).1 = l)
    (her : ((D.curve e).toFun 1).1 = r)
    (hfl : ((D.curve f).toFun 0).1 = l)
    (hfr : ((D.curve f).toFun 1).1 = r)
    (hleft : ((D.curve e).start).2 < ((D.curve f).start).2)
    (hright : ((D.curve f).finish).2 < ((D.curve e).finish).2) :
    D.Crosses e f := by
  let E := arcXHomeomorph (D.curve e) l r hme hel her
  let F := arcXHomeomorph (D.curve f) l r hmf hfl hfr
  let pe : ℝ → ℝ := fun z => (E.symm (stripClamp l r hlr.le z)).val
  let pf : ℝ → ℝ := fun z => (F.symm (stripClamp l r hlr.le z)).val
  have hce : Continuous pe :=
    continuous_subtype_val.comp (E.symm.continuous.comp (continuous_stripClamp l r hlr.le))
  have hcf : Continuous pf :=
    continuous_subtype_val.comp (F.symm.continuous.comp (continuous_stripClamp l r hlr.le))
  have hcl : stripClamp l r hlr.le l = (⟨l, le_rfl, hlr.le⟩ : Set.Icc l r) :=
    stripClamp_eq l r hlr.le (⟨l, le_rfl, hlr.le⟩ : Set.Icc l r)
  have hcr : stripClamp l r hlr.le r = (⟨r, hlr.le, le_rfl⟩ : Set.Icc l r) :=
    stripClamp_eq l r hlr.le (⟨r, hlr.le, le_rfl⟩ : Set.Icc l r)
  have pel : pe l = 0 := by
    dsimp [pe]
    rw [hcl]
    exact arcXHomeomorph_endpoint_left _ _ _ hme hel her hlr.le
  have pfl : pf l = 0 := by
    dsimp [pf]
    rw [hcl]
    exact arcXHomeomorph_endpoint_left _ _ _ hmf hfl hfr hlr.le
  have per : pe r = 1 := by
    dsimp [pe]
    rw [hcr]
    exact arcXHomeomorph_endpoint_right _ _ _ hme hel her hlr.le
  have pfr : pf r = 1 := by
    dsimp [pf]
    rw [hcr]
    exact arcXHomeomorph_endpoint_right _ _ _ hmf hfl hfr hlr.le
  let gap : ℝ → ℝ := fun z => ((D.curve e).toFun (pe z)).2 - ((D.curve f).toFun (pf z)).2
  have hc : Continuous gap :=
    (continuous_snd.comp ((D.curve e).continuous_toFun.comp hce)).sub
      (continuous_snd.comp ((D.curve f).continuous_toFun.comp hcf))
  have hgl : gap l < 0 := by
    dsimp [gap]
    rw [pel, pfl]
    exact sub_neg.mpr hleft
  have hgr : 0 < gap r := by
    dsimp [gap]
    rw [per, pfr]
    exact sub_pos.mpr hright
  obtain ⟨z, hz, hzero⟩ :=
    (intermediate_value_Icc hlr.le hc.continuousOn)
      (show (0 : ℝ) ∈ Set.Icc (gap l) (gap r) from ⟨hgl.le, hgr.le⟩)
  have hzl : l < z := by
    refine lt_of_le_of_ne hz.1 ?_
    intro heq
    rw [← heq] at hzero
    linarith
  have hzr : z < r := by
    refine lt_of_le_of_ne hz.2 ?_
    intro heq
    rw [heq] at hzero
    linarith
  let Z : Set.Icc l r := ⟨z, hz⟩
  have hcz : stripClamp l r hlr.le z = Z := stripClamp_eq l r hlr.le Z
  have heint : IsInteriorParam (pe z) := by
    dsimp [pe]
    rw [hcz]
    exact arcXHomeomorph_symm_interior _ _ _ hme hel her Z hzl hzr
  have hfint : IsInteriorParam (pf z) := by
    dsimp [pf]
    rw [hcz]
    exact arcXHomeomorph_symm_interior _ _ _ hmf hfl hfr Z hzl hzr
  have hex : ((D.curve e).toFun (pe z)).1 = z := by
    dsimp [pe]
    rw [hcz]
    exact congrArg Subtype.val (E.apply_symm_apply Z)
  have hfx : ((D.curve f).toFun (pf z)).1 = z := by
    dsimp [pf]
    rw [hcz]
    exact congrArg Subtype.val (F.apply_symm_apply Z)
  have hy : ((D.curve e).toFun (pe z)).2 = ((D.curve f).toFun (pf z)).2 :=
    sub_eq_zero.mp hzero
  exact ⟨hne, ⟨pe z, pf z, heint, hfint, Prod.ext (hex.trans hfx.symm) hy⟩⟩

end PSS.Topology
