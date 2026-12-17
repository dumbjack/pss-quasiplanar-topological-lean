module

public import PSS.Topology.GeometricClearance

@[expose] public section

noncomputable section
namespace PSS.Topology

/-- A continuous path entering an open set from outside and later leaving
has a maximal interior excursion with both endpoints on the frontier. -/
theorem exists_frontier_excursion (f : ℝ → Point) (hf : Continuous f)
    (U : Set Point) (hU : IsOpen U) (t : ℝ)
    (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (h0 : f 0 ∉ U) (h1 : f 1 ∉ U) (hin : f t ∈ U) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧
      f a ∈ frontier U ∧ f b ∈ frontier U ∧
      ∀ x ∈ Set.Ioo a b, f x ∈ U := by
  let A := Set.Icc (0:ℝ) t ∩ f ⁻¹' Uᶜ
  let B := Set.Icc t (1:ℝ) ∩ f ⁻¹' Uᶜ
  have hclosed : IsClosed (f ⁻¹' Uᶜ) := hU.isClosed_compl.preimage hf
  have hA : IsCompact A := isCompact_Icc.inter_right hclosed
  have hB : IsCompact B := isCompact_Icc.inter_right hclosed
  obtain ⟨a,ha,hamax⟩ := hA.exists_isMaxOn
    ⟨0,⟨⟨le_rfl,ht.1.le⟩,h0⟩⟩ continuous_id.continuousOn
  obtain ⟨b,hb,hbmin⟩ := hB.exists_isMinOn
    ⟨1,⟨⟨ht.2.le,le_rfl⟩,h1⟩⟩ continuous_id.continuousOn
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

/-- If the frontier is contained in a base and a wall, a path avoiding the
wall must return to the base whenever it enters the region. No Jordan
theorem is assumed in the excursion argument. -/
theorem exists_base_return (f : ℝ → Point) (hf : Continuous f)
    (U base wall : Set Point) (hU : IsOpen U)
    (hfront : frontier U ⊆ base ∪ wall)
    (havoid : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ∉ wall)
    (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (h0 : f 0 ∉ U) (h1 : f 1 ∉ U) (hin : f t ∈ U) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < t ∧ t < b ∧ b ≤ 1 ∧
      f a ∈ base ∧ f b ∈ base ∧ ∀ x ∈ Set.Ioo a b, f x ∈ U := by
  obtain ⟨a,b,ha,hat,htb,hb,haF,hbF,hm⟩ :=
    exists_frontier_excursion f hf U hU t ht h0 h1 hin
  have haI : a ∈ Set.Icc (0:ℝ) 1 := ⟨ha, (hat.trans htb).le.trans hb⟩
  have hbI : b ∈ Set.Icc (0:ℝ) 1 := ⟨ha.trans (hat.trans htb).le,hb⟩
  exact ⟨a,b,ha,hat,htb,hb,(hfront haF).resolve_right (havoid a haI),
    (hfront hbF).resolve_right (havoid b hbI),hm⟩

/-- Return endpoints are different for a simple arc. If the base avoids
the original endpoints they are strictly interior parameters. -/
theorem Arc.exists_interior_base_return (a : Arc)
    (U base wall : Set Point) (hU : IsOpen U)
    (hfront : frontier U ⊆ base ∪ wall)
    (havoid : ∀ x ∈ Set.Icc (0:ℝ) 1, a.toFun x ∉ wall)
    (h0B : a.start ∉ base) (h1B : a.finish ∉ base)
    (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (h0 : a.start ∉ U) (h1 : a.finish ∉ U) (hin : a.toFun t ∈ U) :
    ∃ J : ArcInterval, J.lo < t ∧ t < J.hi ∧
      0 < J.lo ∧ J.hi < 1 ∧
      (a.restrictInterval J).start ∈ base ∧
      (a.restrictInterval J).finish ∈ base ∧
      (a.restrictInterval J).start ≠ (a.restrictInterval J).finish ∧
      ∀ x ∈ Set.Ioo J.lo J.hi, a.toFun x ∈ U := by
  obtain ⟨u,v,hu,hut,htv,hv,huB,hvB,hm⟩ :=
    exists_base_return a.toFun a.continuous_toFun U base wall hU hfront
      havoid t ht h0 h1 hin
  let J : ArcInterval := ⟨u,v,hu,hut.trans htv,hv⟩
  have hu0 : 0 < u := lt_of_le_of_ne hu (by
    intro h; exact h0B (by simpa [Arc.start,← h] using huB))
  have hv1 : v < 1 := lt_of_le_of_ne hv (by
    intro h; exact h1B (by simpa [Arc.finish,h] using hvB))
  refine ⟨J,hut,htv,hu0,hv1,?_,?_,(a.restrictInterval J).start_ne_finish,hm⟩
  · simpa [J] using huB
  · simpa [J] using hvB

/-- A natural-valued complexity admits a minimizer in any nonempty
family. This separates the termination argument from geometric surgery. -/
theorem exists_measure_minimum {X : Type*} (P : X → Prop) (cost : X → ℕ)
    (hex : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → cost x ≤ cost y := by
  classical
  have h : ∃ n, ∃ x, P x ∧ cost x = n := by
    obtain ⟨x,hx⟩ := hex
    exact ⟨cost x,x,hx,rfl⟩
  obtain ⟨x,hx,hc⟩ := Nat.find_spec h
  exact ⟨x,hx,fun y hy => hc.le.trans (Nat.find_min' h ⟨y,hy,rfl⟩)⟩

/-- If every bad admissible drawing can be improved with strictly lower
finite complexity while remaining admissible, a good drawing exists. -/
theorem exists_good_of_strict_improvement {X : Type*} (P Bad : X → Prop)
    (cost : X → ℕ) (hex : ∃ x, P x)
    (step : ∀ x, P x → Bad x → ∃ y, P y ∧ cost y < cost x) :
    ∃ x, P x ∧ ¬ Bad x := by
  obtain ⟨x,hx,hmin⟩ := exists_measure_minimum P cost hex
  refine ⟨x,hx,?_⟩
  intro hb
  obtain ⟨y,hy,hlt⟩ := step x hx hb
  exact (not_lt_of_ge (hmin y hy)) hlt


/-- If an arc has no return excursion based on the base of an open
region, and avoids the wall and starts/ends outside, it avoids the
region. This is the exclusion step of minimal-lune removal. -/
theorem Arc.avoids_region_of_no_base_return (a : Arc)
    (U base wall : Set Point) (hU : IsOpen U)
    (hfront : frontier U ⊆ base ∪ wall)
    (havoid : ∀ x ∈ Set.Icc (0:ℝ) 1, a.toFun x ∉ wall)
    (h0B : a.start ∉ base) (h1B : a.finish ∉ base)
    (h0 : a.start ∉ U) (h1 : a.finish ∉ U)
    (hn : ¬ ∃ J : ArcInterval, 0 < J.lo ∧ J.hi < 1 ∧
      (a.restrictInterval J).start ∈ base ∧
      (a.restrictInterval J).finish ∈ base ∧
      (a.restrictInterval J).start ≠ (a.restrictInterval J).finish ∧
      ∀ x ∈ Set.Ioo J.lo J.hi, a.toFun x ∈ U) :
    Disjoint a.closedTrace U := by
  apply Set.disjoint_left.mpr
  rintro x ⟨t,ht,rfl⟩ hi
  rcases eq_or_lt_of_le ht.1 with h | h
  · exact h0 (by simpa [Arc.start,← h] using hi)
  rcases eq_or_lt_of_le ht.2 with h' | h'
  · exact h1 (by simpa [Arc.finish,h'] using hi)
  obtain ⟨J,_,_,hj,hj',hs,hf,hne,hm⟩ :=
    a.exists_interior_base_return U base wall hU hfront havoid h0B h1B t
      ⟨h,h'⟩ h0 h1 hi
  exact hn ⟨J,hj,hj',hs,hf,hne,hm⟩

/-- A proposed shortcut base is safe when every obstacle touching it
has an interior excursion, and each such excursion is excluded by
the minimality condition. The geometric entry hypothesis is explicit. -/
theorem Drawing.safe_base_of_no_returns {V : Type*} [LinearOrder V] [Fintype V]
    {G : SimpleGraph V} (D : Drawing G) (e : Edge G)
    (U base wall : Set Point) (hU : IsOpen U)
    (hfront : frontier U ⊆ base ∪ wall)
    (hvertex : ∀ v, D.vertexPoint v ∉ base)
    (hwall : ∀ f : Edge G, f ≠ e → ¬ D.Crosses e f →
      ∀ x ∈ Set.Icc (0:ℝ) 1, (D.curve f).toFun x ∉ wall)
    (houtside : ∀ v, D.vertexPoint v ∉ U)
    (hentry : ∀ f : Edge G, f ≠ e → ¬ D.Crosses e f →
      ¬ Disjoint (D.curve f).closedTrace base →
      ¬ Disjoint (D.curve f).closedTrace U)
    (hminimal : ∀ f : Edge G, f ≠ e → ¬ D.Crosses e f →
      ¬ ∃ J : ArcInterval, 0 < J.lo ∧ J.hi < 1 ∧
        ((D.curve f).restrictInterval J).start ∈ base ∧
        ((D.curve f).restrictInterval J).finish ∈ base ∧
        ((D.curve f).restrictInterval J).start ≠ ((D.curve f).restrictInterval J).finish ∧
        ∀ x ∈ Set.Ioo J.lo J.hi, (D.curve f).toFun x ∈ U) :
    Disjoint base (D.nonCrossingObstacles e) := by
  apply Set.disjoint_left.mpr
  intro x hx ho
  rcases ho with ho | ho
  · obtain ⟨f,hf⟩ := Set.mem_iUnion.mp ho
    have hd := (D.curve f.1).avoids_region_of_no_base_return U base wall hU hfront
      (hwall f.1 f.2.1 f.2.2)
      (by rw [D.curve_start]; exact hvertex _)
      (by rw [D.curve_finish]; exact hvertex _)
      (by rw [D.curve_start]; exact houtside _)
      (by rw [D.curve_finish]; exact houtside _)
      (hminimal f.1 f.2.1 f.2.2)
    exact hentry f.1 f.2.1 f.2.2
      (fun hh => (Set.disjoint_left.mp hh) hf hx) hd
  · obtain ⟨v,hv⟩ := Set.mem_iUnion.mp ho
    exact hvertex v ((Set.mem_singleton_iff.mp hv) ▸ hx)

/-- Compact safe bases have a positive-clearance neighborhood, including
bases not contained in the old edge's thin interior tube. -/
theorem Drawing.exists_safe_base_tube {V : Type*} [LinearOrder V] [Fintype V]
    {G : SimpleGraph V} (D : Drawing G) (e : Edge G)
    (base : Set Point) (hc : IsCompact base)
    (hs : Disjoint base (D.nonCrossingObstacles e)) :
    ∃ r : ℝ, 0 < r ∧ Disjoint (Metric.thickening r base) (D.nonCrossingObstacles e) := by
  obtain ⟨r,hr,hsep⟩ := Metric.exists_pos_forall_lt_edist hc
    (D.nonCrossingObstacles_closed e) hs
  refine ⟨r,hr,Set.disjoint_left.mpr ?_⟩
  intro x hx ho
  obtain ⟨z,hz,hd⟩ := Metric.mem_thickening_iff.mp hx
  have h := hsep z hz x ho
  rw [edist_dist,dist_comm z x] at h
  exact (not_lt_of_ge (show ENNReal.ofReal (dist x z) ≤ ENNReal.ofReal r from
    ENNReal.ofReal_le_ofReal hd.le)) (by simpa using h)

/-- Local finite complexity can be minimized among all redrawings that
do not increase the crossing relation of the initial drawing. -/
theorem Drawing.exists_normalized_of_improving_step {V : Type*}
    [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    (D : Drawing G) (k : ℕ) (hQ : D.IsKQuasiplanar k)
    (Valid Bad : Drawing G → Prop) (cost : Drawing G → ℕ)
    (hvalid : Valid D)
    (step : ∀ X, Valid X → Bad X → ∃ Y, Valid Y ∧
      (∀ e f, Y.Crosses e f → X.Crosses e f) ∧ cost Y < cost X) :
    ∃ X, Valid X ∧ ¬ Bad X ∧ X.IsKQuasiplanar k ∧
      (∀ e f, X.Crosses e f → D.Crosses e f) := by
  let P : Drawing G → Prop := fun X => Valid X ∧
    ∀ e f, X.Crosses e f → D.Crosses e f
  obtain ⟨X,hX,hgood⟩ := exists_good_of_strict_improvement P Bad cost
    ⟨D,hvalid,fun _ _ h => h⟩ (by
      intro X hX hbad
      obtain ⟨Y,hY,hsub,hlt⟩ := step X hX.1 hbad
      exact ⟨Y,⟨hY,fun e f h => hX.2 e f (hsub e f h)⟩,hlt⟩)
  exact ⟨X,hX.1,hgood,Drawing.quasiplanar_of_crossing_subset D X k hX.2 hQ,hX.2⟩


/-- Generalize the interior surgery from the old arc's tube to an
arbitrary safe region, for example a neighborhood of the lune base.
No new crossing pair is introduced; only the construction of a simple
replacement in the safe region is a remaining obligation. -/
theorem Drawing.exists_redrawing_in_safe_region {V : Type*} [LinearOrder V] [Fintype V]
    {G : SimpleGraph V} (D : Drawing G) (e : Edge G)
    (b : Arc) (J : ArcInterval) (S : Set Point)
    (hb0 : b.start = (D.curve e).start)
    (hb1 : b.finish = (D.curve e).finish)
    (hsafe : Disjoint S (D.nonCrossingObstacles e))
    (hout : ∀ t, IsInteriorParam t → t ∉ Set.Icc J.lo J.hi →
      b.toFun t = (D.curve e).toFun t)
    (hin : ∀ t ∈ Set.Icc J.lo J.hi, b.toFun t ∈ S) :
    ∃ D' : Drawing G, D'.vertexPoint = D.vertexPoint ∧ D'.curve e = b ∧
      (∀ f, f ≠ e → D'.curve f = D.curve f) ∧
      (∀ f g, D'.Crosses f g → D.Crosses f g) := by
  classical
  have hav (w : V) (t : ℝ) (ht : IsInteriorParam t) :
      b.toFun t ≠ D.vertexPoint w := by
    intro he
    by_cases hm : t ∈ Set.Icc J.lo J.hi
    · exact (Set.disjoint_left.mp hsafe) (hin t hm)
        (Or.inr (Set.mem_iUnion.mpr ⟨w,Set.mem_singleton_iff.mpr he⟩))
    · exact D.interior_curve_ne_vertex e w t ht ((hout t ht hm).symm.trans he)
  have hnc (f : Edge G) (hf : f ≠ e) (hn : ¬ D.Crosses e f) :
      ¬ InteriorMeet b (D.curve f) := by
    rintro ⟨s,t,hs,ht,he⟩
    by_cases hm : s ∈ Set.Icc J.lo J.hi
    · exact (Set.disjoint_left.mp hsafe) (hin s hm)
        (Or.inl (Set.mem_iUnion.mpr ⟨⟨f,hf,hn⟩,t,interiorParam_mem ht,he.symm⟩))
    · exact hn ⟨hf.symm,⟨s,t,hs,ht,(hout s hs hm).symm.trans he⟩⟩
  let c : Edge G → Arc := fun f => if f = e then b else D.curve f
  let D' : Drawing G := {
    vertexPoint := D.vertexPoint
    vertexPoint_injective := D.vertexPoint_injective
    curve := c
    curve_start := by
      intro f
      by_cases h : f = e
      · subst f; simpa [c,hb0] using D.curve_start e
      · simpa [c,h] using D.curve_start f
    curve_finish := by
      intro f
      by_cases h : f = e
      · subst f; simpa [c,hb1] using D.curve_finish e
      · simpa [c,h] using D.curve_finish f
    no_unrelated_vertex := by
      intro f w hw₁ hw₂ t ht
      by_cases h : f = e
      · subst f; simpa [c] using hav w t ht
      · simpa [c,h] using D.no_unrelated_vertex f w hw₁ hw₂ t ht }
  have hc : D'.curve e = b := by simp [D',c]
  have ho (f : Edge G) (hf : f ≠ e) : D'.curve f = D.curve f := by simp [D',c,hf]
  have hfirst (f : Edge G) (hf : f ≠ e) (h : D'.Crosses e f) : D.Crosses e f := by
    by_contra hn
    have hm := h.2
    rw [hc,ho f hf] at hm
    exact hnc f hf hn hm
  refine ⟨D',rfl,hc,ho,?_⟩
  intro f g h
  by_cases hf : f = e
  · subst f; exact hfirst g h.1.symm h
  by_cases hg : g = e
  · subst g; exact D.crosses_symm (hfirst f hf (D'.crosses_symm h))
  have hm := h.2
  rw [ho f hf,ho g hg] at hm
  exact ⟨h.1,hm⟩

end PSS.Topology
