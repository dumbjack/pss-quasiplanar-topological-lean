module

public import PSS.Topology.PolygonalDrawingNormalization

@[expose] public section

noncomputable section
namespace PSS.Topology

def horizontalLine : Set Point := {z | z.2 = 0}

/-- A segment whose first endpoint is off the horizontal line has at
most one point of intersection with that line. -/
theorem segment_horizontal_hits_finite (x y : Point) (hx : x.2 ≠ 0) :
    (closedSegment x y ∩ horizontalLine).Finite := by
  apply Set.Subsingleton.finite
  intro z hz w hw
  obtain ⟨s,hs,he⟩ := hz.1
  obtain ⟨t,ht,hf⟩ := hw.1
  have hsz : (1-s)*x.2+s*y.2 = 0 := by
    have h := congrArg Prod.snd he
    change (1-s)*x.2+s*y.2 = z.2 at h
    exact h.trans hz.2
  have htw : (1-t)*x.2+t*y.2 = 0 := by
    have h := congrArg Prod.snd hf
    change (1-t)*x.2+t*y.2 = w.2 at h
    exact h.trans hw.2
  have hne : y.2-x.2 ≠ 0 := by
    intro h
    have h' : y.2 = x.2 := sub_eq_zero.mp h
    rw [h'] at hsz
    apply hx
    linarith
  have hp : (s-t)*(y.2-x.2) = 0 := by linarith
  have heq : s = t := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hne)
  exact he.symm.trans (heq ▸ hf)

theorem indexedChainTrace_horizontal_hits_finite (f : ℕ → Point) (n : ℕ)
    (h : ∀ i < n, (f i).2 ≠ 0) :
    (indexedChainTrace f n ∩ horizontalLine).Finite := by
  have hfin : (⋃ i ∈ Set.Iio n,
      closedSegment (f i) (f (i+1)) ∩ horizontalLine).Finite :=
    (Set.finite_Iio n).biUnion (fun i hi => segment_horizontal_hits_finite _ _ (h i hi))
  apply hfin.subset
  rintro z ⟨⟨i,hi,hz⟩,hw⟩
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,⟨hz,hw⟩⟩⟩

theorem Arc.finite_horizontal_cutHits (a : Arc) (n : ℕ) (f : ℕ → Point)
    (htrace : a.closedTrace = indexedChainTrace f n)
    (h : ∀ i < n, (f i).2 ≠ 0) :
    (a.cutHitParams horizontalLine).Finite := by
  apply Set.Finite.of_injOn (f := a.toFun)
    (t := indexedChainTrace f n ∩ horizontalLine)
  · intro t ht
    exact ⟨htrace ▸ (show a.toFun t ∈ a.closedTrace from ⟨t,interiorParam_mem ht.1,rfl⟩),ht.2⟩
  · exact a.injective_on_unit.mono (fun _ ht => interiorParam_mem ht.1)
  · exact indexedChainTrace_horizontal_hits_finite f n h

theorem Arc.finite_horizontal_side_hits (a : Arc) (n : ℕ) (f : ℕ → Point)
    (htrace : a.closedTrace = indexedChainTrace f n)
    (h : ∀ i < n, (f i).2 ≠ 0) (l r : ℝ) :
    (a.cutHitParams (horizontalBase l r)).Finite :=
  (a.finite_horizontal_cutHits n f htrace h).subset (fun t ht => ⟨ht.1,ht.2.2⟩)


/-- A compact simple arc has continuous inverse on its trace,
expressed in the local form needed for a line hit. -/
theorem Arc.trace_near_parameter (a : Arc) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ a.closedTrace, dist z (a.toFun t) < δ →
      ∃ s ∈ Set.Ioo (t-ε) (t+ε), a.toFun s = z := by
  let Q := Set.Icc (0:ℝ) 1 ∩ (Set.Ioo (t-ε) (t+ε))ᶜ
  let B := a.toFun '' Q
  have hB : IsClosed B :=
    ((isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl).image a.continuous_toFun).isClosed
  have hn : a.toFun t ∉ B := by
    rintro ⟨s,hs,he⟩
    have heq := a.injective_on_unit hs.1 ht he
    subst s
    exact hs.2 ⟨by linarith,by linarith⟩
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hB.isOpen_compl _ hn
  refine ⟨δ,hδ,?_⟩
  intro z hz hd
  obtain ⟨s,hs,he⟩ := hz
  refine ⟨s,?_,he⟩
  by_contra hs'
  exact hsub (Metric.mem_ball.mpr hd) ⟨s,⟨hs,hs'⟩,he⟩

/-- Interior intersection of a straight segment with a line, when
both endpoints avoid the line, has points of both signs arbitrarily
close along the segment. -/
theorem segment_horizontal_both_sides (x y z : Point)
    (hx : x.2 ≠ 0) (hy : y.2 ≠ 0)
    (hz : z ∈ closedSegment x y) (hz0 : z.2 = 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ p ∈ closedSegment x y, ∃ q ∈ closedSegment x y,
      dist p z < δ ∧ dist q z < δ ∧ 0 < p.2 ∧ q.2 < 0 := by
  obtain ⟨t,ht,rfl⟩ := hz
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by
    intro he; rw [← he,segmentPoint_zero] at hz0; exact hx hz0)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by
    intro he; rw [he,segmentPoint_one] at hz0; exact hy hz0)
  have hcont : Continuous (segmentPoint x y) := by unfold segmentPoint; fun_prop
  obtain ⟨r,hr,hc⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := t)) δ hδ
  let d := min r (min t (1-t))/2
  have hmin : 0 < min r (min t (1-t)) := lt_min hr (lt_min ht0 (sub_pos.mpr ht1))
  have hd : 0 < d := by dsimp [d]; linarith
  have hdr : d < r := by
    have hh := min_le_left r (min t (1-t))
    dsimp [d] at hd ⊢; linarith
  have hdt : d < t := by
    have hh := (min_le_right r (min t (1-t))).trans (min_le_left t (1-t))
    dsimp [d] at hd ⊢; linarith
  have hd1 : d < 1-t := by
    have hh := (min_le_right r (min t (1-t))).trans (min_le_right t (1-t))
    dsimp [d] at hd ⊢; linarith
  let p := segmentPoint x y (t+d)
  let q := segmentPoint x y (t-d)
  have hp : p ∈ closedSegment x y := ⟨t+d,⟨by linarith,by linarith⟩,rfl⟩
  have hq : q ∈ closedSegment x y := ⟨t-d,⟨by linarith,by linarith⟩,rfl⟩
  have hpD : dist p (segmentPoint x y t) < δ := by
    apply hc
    rw [Real.dist_eq,show t+d-t=d by ring,abs_of_pos hd]
    exact hdr
  have hqD : dist q (segmentPoint x y t) < δ := by
    apply hc
    rw [Real.dist_eq,show t-d-t= -d by ring,abs_neg,abs_of_pos hd]
    exact hdr
  have hpY : p.2 = d*(y.2-x.2) := by
    change (1-t)*x.2+t*y.2=0 at hz0
    dsimp [p,segmentPoint]; linarith
  have hqY : q.2 = -d*(y.2-x.2) := by
    change (1-t)*x.2+t*y.2=0 at hz0
    dsimp [q,segmentPoint]; linarith
  have hne : y.2 ≠ x.2 := by
    intro he
    change (1-t)*x.2+t*y.2=0 at hz0
    rw [he] at hz0
    apply hx; linarith
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨q,hq,p,hp,hqD,hpD,by rw [hqY]; exact mul_pos_of_neg_of_neg (neg_neg_of_pos hd) (sub_neg.mpr h),
      by rw [hpY]; exact mul_neg_of_pos_of_neg hd (sub_neg.mpr h)⟩
  · exact ⟨p,hp,q,hq,hpD,hqD,by rw [hpY]; exact mul_pos hd (sub_pos.mpr h),
      by rw [hqY]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hd) (sub_pos.mpr h)⟩

theorem Arc.both_signs_near_horizontal_hit (a : Arc) (n : ℕ) (f : ℕ → Point)
    (htrace : a.closedTrace = indexedChainTrace f n)
    (h : ∀ i ≤ n, (f i).2 ≠ 0)
    (t : ℝ) (ht : IsInteriorParam t) (hz : (a.toFun t).2 = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ s ∈ Set.Ioo (t-ε) (t+ε), ∃ u ∈ Set.Ioo (t-ε) (t+ε),
      0 < (a.toFun s).2 ∧ (a.toFun u).2 < 0 := by
  have hm : a.toFun t ∈ indexedChainTrace f n :=
    htrace ▸ (show a.toFun t ∈ a.closedTrace from ⟨t,interiorParam_mem ht,rfl⟩)
  obtain ⟨i,hi,hm⟩ := hm
  obtain ⟨δ,hδ,H⟩ := a.trace_near_parameter t (interiorParam_mem ht) ε hε
  obtain ⟨p,hp,q,hq,hpD,hqD,hpY,hqY⟩ :=
    segment_horizontal_both_sides (f i) (f (i+1)) (a.toFun t)
      (h i hi.le) (h (i+1) (by omega)) hm hz δ hδ
  obtain ⟨s,hs,he⟩ := H p (htrace.symm ▸ (show p ∈ indexedChainTrace f n from ⟨i,hi,hp⟩)) hpD
  obtain ⟨u,hu,hf⟩ := H q (htrace.symm ▸ (show q ∈ indexedChainTrace f n from ⟨i,hi,hq⟩)) hqD
  exact ⟨s,hs,u,hu,he.symm ▸ hpY,hf.symm ▸ hqY⟩


theorem interval_sign_flip_has_zero (f : ℝ → ℝ) (hf : Continuous f)
    (l r s t : ℝ) (hs : s ∈ Set.Ioo l r) (ht : t ∈ Set.Ioo l r)
    (hp : 0 < f s) (hn : f t < 0) :
    ∃ u ∈ Set.Ioo l r, f u = 0 := by
  rcases le_total s t with h | h
  · obtain ⟨u,hu,he⟩ := intermediate_value_Icc' h hf.continuousOn
      (show (0:ℝ) ∈ Set.Icc (f t) (f s) from ⟨hn.le,hp.le⟩)
    exact ⟨u,⟨hs.1.trans_le hu.1,hu.2.trans_lt ht.2⟩,he⟩
  · obtain ⟨u,hu,he⟩ := intermediate_value_Icc h hf.continuousOn
      (show (0:ℝ) ∈ Set.Icc (f t) (f s) from ⟨hn.le,hp.le⟩)
    exact ⟨u,⟨ht.1.trans_le hu.1,hu.2.trans_lt hs.2⟩,he⟩

theorem interval_positive_of_nozero (f : ℝ → ℝ) (hf : Continuous f)
    (l r s : ℝ) (hs : s ∈ Set.Ioo l r) (hp : 0 < f s)
    (hzero : ∀ t ∈ Set.Ioo l r, f t ≠ 0) :
    ∀ t ∈ Set.Ioo l r, 0 < f t := by
  intro t ht
  by_contra! hn
  have hn' : f t < 0 := lt_of_le_of_ne hn (hzero t ht)
  obtain ⟨u,hu,he⟩ := interval_sign_flip_has_zero f hf l r s t hs ht hp hn'
  exact hzero u hu he

theorem interval_negative_of_nozero (f : ℝ → ℝ) (hf : Continuous f)
    (l r s : ℝ) (hs : s ∈ Set.Ioo l r) (hn : f s < 0)
    (hzero : ∀ t ∈ Set.Ioo l r, f t ≠ 0) :
    ∀ t ∈ Set.Ioo l r, f t < 0 := by
  intro t ht
  by_contra! hp
  have hp' : 0 < f t := lt_of_le_of_ne hp (hzero t ht).symm
  obtain ⟨u,hu,he⟩ := interval_sign_flip_has_zero f hf l r t s ht hs hp' hn
  exact hzero u hu he

/-- Finite horizontal hits and both signs arbitrarily close to an
interior hit imply a genuine local sign-changing crossing. -/
theorem Arc.transverse_of_finite_both_signs (a : Arc) (t : ℝ)
    (ht : IsInteriorParam t) (hz : (a.toFun t).2 = 0)
    (hfin : (a.cutHitParams horizontalLine).Finite)
    (hboth : ∀ ε > 0, ∃ s ∈ Set.Ioo (t-ε) (t+ε), ∃ u ∈ Set.Ioo (t-ε) (t+ε),
      0 < (a.toFun s).2 ∧ (a.toFun u).2 < 0) :
    a.TransverseAt t := by
  let B := a.cutHitParams horizontalLine \ {t}
  have hB : IsClosed B := (hfin.subset (show B ⊆ a.cutHitParams horizontalLine from fun _ h => h.1)).isClosed
  have hn : t ∉ B := fun h => h.2 rfl
  obtain ⟨r,hr,hrB⟩ := Metric.isOpen_iff.mp hB.isOpen_compl t hn
  let ε := min r (min t (1-t))/2
  have hmin : 0 < min r (min t (1-t)) := lt_min hr (lt_min ht.1 (sub_pos.mpr ht.2))
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hεr : ε < r := by
    have hh := min_le_left r (min t (1-t))
    dsimp [ε] at hε ⊢; linarith
  have hεt : ε < t := by
    have hh := (min_le_right r (min t (1-t))).trans (min_le_left t (1-t))
    dsimp [ε] at hε ⊢; linarith
  have hε1 : ε < 1-t := by
    have hh := (min_le_right r (min t (1-t))).trans (min_le_right t (1-t))
    dsimp [ε] at hε ⊢; linarith
  have hzero (s : ℝ) (hs : s ∈ Set.Ioo (t-ε) (t+ε)) (hne : s ≠ t) :
      (a.toFun s).2 ≠ 0 := by
    intro he
    have hsB : s ∈ B := ⟨⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,he⟩,hne⟩
    have hdist : dist s t < r := by
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith [hs.1,hs.2]
    exact hrB (Metric.mem_ball.mpr hdist) hsB
  let f : ℝ → ℝ := fun s => (a.toFun s).2
  have hf : Continuous f := a.continuous_toFun.snd
  have hL (s : ℝ) (hs : s ∈ Set.Ioo (t-ε) t) : f s ≠ 0 :=
    hzero s ⟨hs.1,by linarith [hs.2]⟩ hs.2.ne
  have hR (s : ℝ) (hs : s ∈ Set.Ioo t (t+ε)) : f s ≠ 0 :=
    hzero s ⟨by linarith [hs.1],hs.2⟩ hs.1.ne'
  obtain ⟨s,hs,u,hu,hp,hm⟩ := hboth ε hε
  have hst : s ≠ t := by intro he; rw [he,hz] at hp; linarith
  have hut : u ≠ t := by intro he; rw [he,hz] at hm; linarith
  refine ⟨ε,hε,?_⟩
  rcases lt_or_gt_of_ne hst with hsL | hsR
  · have hposL := interval_positive_of_nozero f hf (t-ε) t s ⟨hs.1,hsL⟩ hp hL
    have huR : t < u := by
      by_contra! hh
      have huL : u < t := lt_of_le_of_ne hh hut
      exact (not_lt_of_ge (hposL u ⟨hu.1,huL⟩).le) hm
    exact Or.inr ⟨hposL,interval_negative_of_nozero f hf t (t+ε) u ⟨huR,hu.2⟩ hm hR⟩
  · have hposR := interval_positive_of_nozero f hf t (t+ε) s ⟨hsR,hs.2⟩ hp hR
    have huL : u < t := by
      by_contra! hh
      have huR : t < u := lt_of_le_of_ne hh hut.symm
      exact (not_lt_of_ge (hposR u ⟨huR,hu.2⟩).le) hm
    exact Or.inl ⟨interval_negative_of_nozero f hf (t-ε) t u ⟨hu.1,huL⟩ hm hL,hposR⟩

/-- A polygonal arc is transverse to a horizontal line whenever all
vertices of a finite segment representation avoid that line. -/
theorem Arc.transverse_horizontal_of_polygonal (a : Arc) (n : ℕ) (f : ℕ → Point)
    (htrace : a.closedTrace = indexedChainTrace f n)
    (h : ∀ i ≤ n, (f i).2 ≠ 0)
    (t : ℝ) (ht : IsInteriorParam t) (hz : (a.toFun t).2 = 0) :
    a.TransverseAt t :=
  a.transverse_of_finite_both_signs t ht hz
    (a.finite_horizontal_cutHits n f htrace (fun i hi => h i hi.le))
    (a.both_signs_near_horizontal_hit n f htrace h t ht hz)

end PSS.Topology
