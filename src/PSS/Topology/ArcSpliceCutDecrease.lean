module

public import PSS.Topology.LuneExcursions

@[expose] public section

noncomputable section
namespace PSS.Topology

/-- Replace the parameter interval by a continuous injective path segment.
The two seams agree and the new segment avoids the retained old arc,
which are sufficient for continuity and simplicity of the result. -/
def Arc.splice (a : Arc) (J : ArcInterval) (b : ℝ → Point)
    (hc : Continuous b)
    (hlo : b J.lo = a.toFun J.lo) (hhi : b J.hi = a.toFun J.hi)
    (hi : Set.InjOn b (Set.Icc J.lo J.hi))
    (hsep : ∀ s ∈ Set.Icc J.lo J.hi, ∀ t ∈ Set.Icc (0:ℝ) 1,
      t ∉ Set.Icc J.lo J.hi → b s ≠ a.toFun t) : Arc where
  toFun := (Set.Icc J.lo J.hi).piecewise b a.toFun
  continuous_toFun := by
    apply Continuous.piecewise _ hc a.continuous_toFun
    intro t ht
    rw [frontier_Icc J.lo_lt_hi.le] at ht
    rcases ht with ht | ht
    · simpa [ht] using hlo
    · have he : t = J.hi := ht
      simpa [he] using hhi
  injective_on_unit := by
    intro s hs t ht he
    by_cases hS : s ∈ Set.Icc J.lo J.hi <;> by_cases hT : t ∈ Set.Icc J.lo J.hi
    · rw [Set.piecewise_eq_of_mem _ _ _ hS,Set.piecewise_eq_of_mem _ _ _ hT] at he
      exact hi hS hT he
    · rw [Set.piecewise_eq_of_mem _ _ _ hS,Set.piecewise_eq_of_notMem _ _ _ hT] at he
      exact False.elim (hsep s hS t ht hT he)
    · rw [Set.piecewise_eq_of_notMem _ _ _ hS,Set.piecewise_eq_of_mem _ _ _ hT] at he
      exact False.elim (hsep t hT s hs hS he.symm)
    · rw [Set.piecewise_eq_of_notMem _ _ _ hS,Set.piecewise_eq_of_notMem _ _ _ hT] at he
      exact a.injective_on_unit hs ht he

/-- A single geometric cut set may be the union of all triangulation
sides; count distinct interior parameters rather than path lengths. -/
def Arc.cutHitParams (a : Arc) (C : Set Point) : Set ℝ :=
  {t | IsInteriorParam t ∧ a.toFun t ∈ C}

theorem cutHitParams_subset_of_replacement (a b : Arc) (J : ArcInterval)
    (C : Set Point)
    (hout : ∀ t, IsInteriorParam t → t ∉ Set.Icc J.lo J.hi →
      b.toFun t = a.toFun t)
    (havoid : ∀ t ∈ Set.Icc J.lo J.hi, b.toFun t ∉ C) :
    b.cutHitParams C ⊆ a.cutHitParams C := by
  intro t ht
  have ht' : IsInteriorParam t ∧ b.toFun t ∈ C := ht
  by_cases hm : t ∈ Set.Icc J.lo J.hi
  · exact False.elim (havoid t hm ht'.2)
  · exact ⟨ht'.1,(hout t ht'.1 hm) ▸ ht'.2⟩

/-- Removing even one old cut-hit parameter without creating any new
ones strictly decreases the actual finite cut count. -/
theorem cutHitParams_card_lt_of_replacement (a b : Arc) (J : ArcInterval)
    (C : Set Point) (hfin : (a.cutHitParams C).Finite)
    (hout : ∀ t, IsInteriorParam t → t ∉ Set.Icc J.lo J.hi →
      b.toFun t = a.toFun t)
    (havoid : ∀ t ∈ Set.Icc J.lo J.hi, b.toFun t ∉ C)
    (hold : ∃ t ∈ Set.Icc J.lo J.hi, IsInteriorParam t ∧ a.toFun t ∈ C) :
    ∃ hb : (b.cutHitParams C).Finite,
      hb.toFinset.card < hfin.toFinset.card := by
  classical
  have hsub := cutHitParams_subset_of_replacement a b J C hout havoid
  let hb := hfin.subset hsub
  have hfs : hb.toFinset ⊆ hfin.toFinset := fun t ht => hfin.mem_toFinset.mpr (hsub (hb.mem_toFinset.mp ht))
  refine ⟨hb,Finset.card_lt_card ((Finset.ssubset_iff_of_subset hfs).mpr ?_)⟩
  obtain ⟨t,ht,hi,hc⟩ := hold
  exact ⟨t,hfin.mem_toFinset.mpr ⟨hi,hc⟩,fun hm =>
    havoid t ht (hb.mem_toFinset.mp hm).2⟩


/-- With finite cuts, the actual total cut-hit complexity of a drawing
strictly decreases if one edge loses a hit and all other arcs are kept. -/
theorem Drawing.cutHitTotal_strict_decrease {V : Type*} [LinearOrder V]
    [Fintype V] {G : SimpleGraph V} (D D' : Drawing G)
    (e : Edge G) (C : Set Point)
    (hfin : ∀ f : Edge G, ((D.curve f).cutHitParams C).Finite)
    (hf' : ((D'.curve e).cutHitParams C).Finite)
    (hother : ∀ f, f ≠ e → D'.curve f = D.curve f)
    (hdec : hf'.toFinset.card < (hfin e).toFinset.card) :
    ∃ hfin' : ∀ f : Edge G, ((D'.curve f).cutHitParams C).Finite,
      (∑ f : Edge G, (hfin' f).toFinset.card) <
        ∑ f : Edge G, (hfin f).toFinset.card := by
  classical
  have hfin' (f : Edge G) : ((D'.curve f).cutHitParams C).Finite := by
    by_cases h : f = e
    · subst f; exact hf'
    · rw [hother f h]; exact hfin f
  have heq (f : Edge G) (h : f ≠ e) :
      (hfin' f).toFinset = (hfin f).toFinset := by
    ext t
    simp only [Set.Finite.mem_toFinset,hother f h]
  refine ⟨hfin',Finset.sum_lt_sum (fun f _ => ?_) ⟨e,Finset.mem_univ _,hdec⟩⟩
  by_cases h : f = e
  · subst f; exact hdec.le
  · rw [heq f h]

/-- Complete the abstract local surgery step from a proposed injective
connector: build the arc, redraw the graph, preserve crossing pairs,
and strictly decrease the actual sum of interior cut hits. -/
theorem Drawing.safe_splice_decreases_cuts {V : Type*} [LinearOrder V]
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
  exact ⟨D',hv,hcross,D.cutHitTotal_strict_decrease D' e C hfin hf' ho hd'⟩

end PSS.Topology
