module

public import PSS.Topology.HorizontalReturnRealization

@[expose] public section
open unitInterval
noncomputable section
namespace PSS.Topology

/-- Local sign-changing crossings, without assuming differentiability. -/
def Arc.TransverseAt (a : Arc) (t : ℝ) : Prop :=
  ∃ ε > 0,
    (∀ s ∈ Set.Ioo (t-ε) t, (a.toFun s).2 < 0) ∧
      (∀ s ∈ Set.Ioo t (t+ε), 0 < (a.toFun s).2) ∨
    (∀ s ∈ Set.Ioo (t-ε) t, 0 < (a.toFun s).2) ∧
      (∀ s ∈ Set.Ioo t (t+ε), (a.toFun s).2 < 0)

theorem Arc.positive_near_transverse (a : Arc) (t : ℝ)
    (ht : a.TransverseAt t) (u v : ℝ) (hut : u < t) (htv : t < v)
    (r : ℝ) (hr : 0 < r) :
    ∃ s ∈ Set.Ioo u v, dist (a.toFun s) (a.toFun t) < r ∧ 0 < (a.toFun s).2 := by
  obtain ⟨ε,hε,h⟩ := ht
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp a.continuous_toFun.continuousAt r hr
  let d := min (min ε δ) (min (t-u) (v-t)) / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hde : d < ε := by
    have hh := (min_le_left (min ε δ) (min (t-u) (v-t))).trans (min_le_left ε δ)
    dsimp [d] at hd ⊢; linarith
  have hdd : d < δ := by
    have hh := (min_le_left (min ε δ) (min (t-u) (v-t))).trans (min_le_right ε δ)
    dsimp [d] at hd ⊢; linarith
  have hdu : d < t-u := by
    have hh := (min_le_right (min ε δ) (min (t-u) (v-t))).trans (min_le_left (t-u) (v-t))
    dsimp [d] at hd ⊢; linarith
  have hdv : d < v-t := by
    have hh := (min_le_right (min ε δ) (min (t-u) (v-t))).trans (min_le_right (t-u) (v-t))
    dsimp [d] at hd ⊢; linarith
  rcases h with h | h
  · refine ⟨t+d,⟨by linarith,by linarith⟩,hc ?_,h.2 _ ⟨by linarith,by linarith⟩⟩
    rw [Real.dist_eq,show t+d-t=d by ring,abs_of_pos hd]; exact hdd
  · refine ⟨t-d,⟨by linarith,by linarith⟩,hc ?_,h.1 _ ⟨by linarith,by linarith⟩⟩
    rw [Real.dist_eq,show t-d-t= -d by ring,abs_neg,abs_of_pos hd]; exact hdd

theorem Arc.negative_tails_of_return (a : Arc) (l h : ℝ)
    (hl : 0 < l) (hlh : l < h) (hh : h < 1)
    (hL : a.TransverseAt l) (hH : a.TransverseAt h)
    (hinside : ∀ t ∈ Set.Ioo l h, 0 < (a.toFun t).2) :
    ∃ u v : ℝ, 0 < u ∧ u < l ∧ h < v ∧ v < 1 ∧
      (∀ t ∈ Set.Ico u l, (a.toFun t).2 < 0) ∧
      (∀ t ∈ Set.Ioc h v, (a.toFun t).2 < 0) := by
  obtain ⟨ε,hε,hleft⟩ := hL
  obtain ⟨δ,hδ,hright⟩ := hH
  have hleft' : ∀ t ∈ Set.Ioo (l-ε) l, (a.toFun t).2 < 0 := by
    rcases hleft with H | H
    · exact H.1
    · let t := l + min ε (h-l)/2
      have hp : 0 < min ε (h-l) := lt_min hε (sub_pos.mpr hlh)
      have h₁ := min_le_left ε (h-l)
      have h₂ := min_le_right ε (h-l)
      have hpos := hinside t ⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩
      have hn := H.2 t ⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩
      exact False.elim ((not_lt_of_ge hpos.le) hn)
  have hright' : ∀ t ∈ Set.Ioo h (h+δ), (a.toFun t).2 < 0 := by
    rcases hright with h' | h'
    · let t := h - min δ (h-l)/2
      have hp : 0 < min δ (h-l) := lt_min hδ (sub_pos.mpr hlh)
      have h₁ := min_le_left δ (h-l)
      have h₂ := min_le_right δ (h-l)
      have hpos := hinside t ⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩
      have hn := h'.1 t ⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩
      exact False.elim ((not_lt_of_ge hpos.le) hn)
    · exact h'.2
  let u := l - min ε l / 2
  let v := h + min δ (1-h) / 2
  have hu : 0 < min ε l := lt_min hε hl
  have hv : 0 < min δ (1-h) := lt_min hδ (sub_pos.mpr hh)
  have hu₁ := min_le_left ε l
  have hu₂ := min_le_right ε l
  have hv₁ := min_le_left δ (1-h)
  have hv₂ := min_le_right δ (1-h)
  refine ⟨u,v,by dsimp [u]; linarith,by dsimp [u]; linarith,
    by dsimp [v]; linarith,by dsimp [v]; linarith,?_ ,?_⟩
  · intro t ht
    exact hleft' t ⟨by have h := ht.1; dsimp [u] at h; linarith,ht.2⟩
  · intro t ht
    exact hright' t ⟨ht.1,by have h := ht.2; dsimp [v] at h; linarith⟩

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

def Drawing.StrongHorizontalTransverse (D : Drawing G) (a b : ℝ) : Prop :=
  ∀ (e : Edge G) (t : ℝ), IsInteriorParam t →
    (D.curve e).toFun t ∈ horizontalBase a b → (D.curve e).TransverseAt t

theorem Drawing.strongHorizontalTransverse_imp (D : Drawing G) (a b : ℝ)
    (ht : D.StrongHorizontalTransverse a b) : HorizontalTransverse D a b := by
  intro e t hi hm r hr
  obtain ⟨s,hs,hd,hp⟩ := (D.curve e).positive_near_transverse t (ht e t hi hm) 0 1 hi.1 hi.2 r hr
  exact ⟨s,⟨hs.1.le,hs.2.le⟩,hd,hp⟩

theorem exists_frontier_excursion_on (f : ℝ → Point) (hf : Continuous f)
    (U : Set Point) (hU : IsOpen U) (u t v : ℝ)
    (ht : t ∈ Set.Ioo u v)
    (h0 : f u ∉ U) (h1 : f v ∉ U) (hin : f t ∈ U) :
    ∃ a b : ℝ, u ≤ a ∧ a < t ∧ t < b ∧ b ≤ v ∧
      f a ∈ frontier U ∧ f b ∈ frontier U ∧
      ∀ x ∈ Set.Ioo a b, f x ∈ U := by
  let A := Set.Icc u t ∩ f ⁻¹' Uᶜ
  let B := Set.Icc t v ∩ f ⁻¹' Uᶜ
  have hclosed : IsClosed (f ⁻¹' Uᶜ) := hU.isClosed_compl.preimage hf
  have hA : IsCompact A := isCompact_Icc.inter_right hclosed
  have hB : IsCompact B := isCompact_Icc.inter_right hclosed
  obtain ⟨a,ha,hamax⟩ := hA.exists_isMaxOn
    ⟨u,⟨⟨le_rfl,ht.1.le⟩,h0⟩⟩ continuous_id.continuousOn
  obtain ⟨b,hb,hbmin⟩ := hB.exists_isMinOn
    ⟨v,⟨⟨ht.2.le,le_rfl⟩,h1⟩⟩ continuous_id.continuousOn
  have hat : a < t := lt_of_le_of_ne ha.1.2 (by
    intro he; exact ha.2 (he ▸ hin))
  have htb : t < b := lt_of_le_of_ne hb.1.1 (by
    intro he; exact hb.2 (he ▸ hin))
  have hmid (x : ℝ) (hx : x ∈ Set.Ioo a b) : f x ∈ U := by
    by_contra hn
    by_cases hxt : x ≤ t
    · have hxA : x ∈ A := ⟨⟨ha.1.1.trans hx.1.le,hxt⟩,hn⟩
      exact (not_lt_of_ge (hamax hxA)) hx.1
    · have hxB : x ∈ B := ⟨⟨le_of_lt (lt_of_not_ge hxt),hx.2.le.trans hb.1.2⟩,hn⟩
      exact (not_lt_of_ge (hbmin hxB)) hx.2
  have hab : a < b := hat.trans htb
  have hcl : Set.Icc a b ⊆ closure (f ⁻¹' U) := by
    rw [← closure_Ioo hab.ne]
    exact closure_mono hmid
  have hfront (x : ℝ) (hx : x ∈ Set.Icc a b) (hn : f x ∉ U) :
      f x ∈ frontier U := by
    apply hf.frontier_preimage_subset U
    rw [frontier, (hU.preimage hf).interior_eq]
    exact ⟨hcl hx,hn⟩
  exact ⟨a,b,ha.1.1,hat,htb,hb.1.2,
    hfront a ⟨le_rfl,hab.le⟩ ha.2,
    hfront b ⟨hab.le,le_rfl⟩ hb.2,hmid⟩


end PSS.Topology
