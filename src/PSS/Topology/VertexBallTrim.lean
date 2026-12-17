module

public import PSS.Topology.PolygonalChainMinimal

@[expose] public section

noncomputable section
namespace PSS.Topology

/-- The last sphere hit before the endpoint. Arbitrary oscillations
near the initial vertex do not affect the retained portion. -/
theorem Arc.last_ball_exit (a : Arc) (r : ℝ) (hr : 0 < r)
    (hfar : r < dist a.finish a.start) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1, dist (a.toFun s) a.start = r ∧
      ∀ t ∈ Set.Ioc s 1, r < dist (a.toFun t) a.start := by
  let f : ℝ → ℝ := fun t => dist (a.toFun t) a.start
  have hf : Continuous f := a.continuous_toFun.dist continuous_const
  have h0 : f 0 = 0 := dist_self _
  have h1 : r < f 1 := hfar
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    hf.continuousOn (show r ∈ Set.Icc (f 0) (f 1) from ⟨h0.symm ▸ hr.le,h1.le⟩)
  let K := Set.Icc (0:ℝ) 1 ∩ f ⁻¹' {r}
  have hc : IsCompact K := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  obtain ⟨s,hs,hm⟩ := hc.exists_isMaxOn ⟨t,ht,he⟩ continuous_id.continuousOn
  have hsEq : f s = r := hs.2
  have hs0 : 0 < s := lt_of_le_of_ne hs.1.1 (by
    intro h; rw [← h,h0] at hsEq; linarith)
  have hs1 : s < 1 := lt_of_le_of_ne hs.1.2 (by
    intro h; rw [h] at hsEq; linarith)
  refine ⟨s,⟨hs0,hs1⟩,hsEq,?_⟩
  intro u hu
  change r < f u
  by_contra! hn
  obtain ⟨v,hv,hve⟩ := intermediate_value_Icc hu.2 hf.continuousOn
    (show r ∈ Set.Icc (f u) (f 1) from ⟨hn,h1.le⟩)
  have hvK : v ∈ K := ⟨⟨hs0.le.trans (hu.1.le.trans hv.1),hv.2⟩,hve⟩
  have hh := hm hvK
  change v ≤ s at hh
  exact (not_lt_of_ge (hv.1.trans hh)) hu.1

/-- The first sphere hit of a terminal vertex; all earlier parameters
are strictly outside its ball. -/
theorem Arc.first_ball_entry (a : Arc) (r : ℝ) (hr : 0 < r)
    (hfar : r < dist a.start a.finish) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1, dist (a.toFun s) a.finish = r ∧
      ∀ t ∈ Set.Ico 0 s, r < dist (a.toFun t) a.finish := by
  let f : ℝ → ℝ := fun t => dist (a.toFun t) a.finish
  have hf : Continuous f := a.continuous_toFun.dist continuous_const
  have h0 : r < f 0 := hfar
  have h1 : f 1 = 0 := dist_self _
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num)
    hf.continuousOn (show r ∈ Set.Icc (f 1) (f 0) from ⟨h1.symm ▸ hr.le,h0.le⟩)
  let K := Set.Icc (0:ℝ) 1 ∩ f ⁻¹' {r}
  have hc : IsCompact K := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  obtain ⟨s,hs,hm⟩ := hc.exists_isMinOn ⟨t,ht,he⟩ continuous_id.continuousOn
  have hsEq : f s = r := hs.2
  have hs0 : 0 < s := lt_of_le_of_ne hs.1.1 (by
    intro h; rw [← h] at hsEq; linarith)
  have hs1 : s < 1 := lt_of_le_of_ne hs.1.2 (by
    intro h; rw [h,h1] at hsEq; linarith)
  refine ⟨s,⟨hs0,hs1⟩,hsEq,?_⟩
  intro u hu
  change r < f u
  by_contra! hn
  obtain ⟨v,hv,hve⟩ := intermediate_value_Icc' hu.1 hf.continuousOn
    (show r ∈ Set.Icc (f u) (f 0) from ⟨hn,h0.le⟩)
  have hvK : v ∈ K := ⟨⟨hv.1,hv.2.trans (hu.2.le.trans hs1.le)⟩,hve⟩
  have hh := hm hvK
  change s ≤ v at hh
  exact (not_lt_of_ge (hh.trans hv.2)) hu.2


variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

/-- Include the opposite half of every incident edge in the vertex
obstruction, so last exits and first entries occur in the correct order. -/
def Drawing.trimObstacles (D : Drawing G) (v : V) : Set Point :=
  D.vertexObstacles v ∪
    (⋃ e : {e : Edge G // e.source = v},
      (D.curve e.1).toFun '' Set.Icc (1/2:ℝ) 1) ∪
    (⋃ e : {e : Edge G // e.target = v},
      (D.curve e.1).toFun '' Set.Icc (0:ℝ) (1/2))

theorem Drawing.trimObstacles_closed (D : Drawing G) (v : V) :
    IsClosed (D.trimObstacles v) := by
  unfold Drawing.trimObstacles
  exact ((D.vertexObstacles_closed v).union
    (isClosed_iUnion_of_finite (fun e : {e : Edge G // e.source = v} =>
      (isCompact_Icc.image (D.curve e.1).continuous_toFun).isClosed))).union
    (isClosed_iUnion_of_finite (fun e : {e : Edge G // e.target = v} =>
      (isCompact_Icc.image (D.curve e.1).continuous_toFun).isClosed))

theorem Drawing.vertex_notMem_trimObstacles (D : Drawing G) (v : V) :
    D.vertexPoint v ∉ D.trimObstacles v := by
  rintro ((h | h) | h)
  · exact D.vertex_notMem_obstacles v h
  · obtain ⟨e,he⟩ := Set.mem_iUnion.mp h
    obtain ⟨t,ht,heq⟩ := he
    have hstart : (D.curve e.1).toFun 0 = D.vertexPoint v := by
      exact (D.curve_start e.1).trans (congrArg D.vertexPoint e.2)
    have ht0 := (D.curve e.1).injective_on_unit
      ⟨by linarith [ht.1],ht.2⟩ (by norm_num) (heq.trans hstart.symm)
    linarith [ht.1]
  · obtain ⟨e,he⟩ := Set.mem_iUnion.mp h
    obtain ⟨t,ht,heq⟩ := he
    have hfinish : (D.curve e.1).toFun 1 = D.vertexPoint v := by
      exact (D.curve_finish e.1).trans (congrArg D.vertexPoint e.2)
    have ht1 := (D.curve e.1).injective_on_unit
      ⟨ht.1,by linarith [ht.2]⟩ (by norm_num) (heq.trans hfinish.symm)
    linarith [ht.2]

/-- Simultaneous pairwise disjoint vertex balls. The radius is shrunk
by a factor of four, so disjointness holds even for closed balls. -/
theorem Drawing.exists_disjoint_trim_balls (D : Drawing G) :
    ∃ r : V → ℝ, (∀ v, 0 < r v) ∧
      (∀ v, Disjoint (Metric.closedBall (D.vertexPoint v) (r v)) (D.trimObstacles v)) ∧
      (∀ v w, v ≠ w →
        Disjoint (Metric.closedBall (D.vertexPoint v) (r v))
          (Metric.closedBall (D.vertexPoint w) (r w))) := by
  have h (v : V) : ∃ d > 0, Metric.ball (D.vertexPoint v) d ⊆ (D.trimObstacles v)ᶜ :=
    Metric.isOpen_iff.mp (D.trimObstacles_closed v).isOpen_compl _ (D.vertex_notMem_trimObstacles v)
  choose d hd hsub using h
  let r : V → ℝ := fun v => d v / 4
  refine ⟨r,fun v => div_pos (hd v) (by norm_num),?_ ,?_⟩
  · intro v
    apply Set.disjoint_left.mpr
    intro x hx ho
    have hh := Metric.mem_closedBall.mp hx
    change dist x (D.vertexPoint v) ≤ d v / 4 at hh
    exact hsub v (Metric.mem_ball.mpr (by linarith [hd v])) ho
  · intro v w hne
    have hw : D.vertexPoint w ∈ D.trimObstacles v :=
      Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨w,hne.symm⟩,rfl⟩)))
    have hv : D.vertexPoint v ∈ D.trimObstacles w :=
      Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨v,hne⟩,rfl⟩)))
    have hdist₁ : d v ≤ dist (D.vertexPoint w) (D.vertexPoint v) := by
      by_contra! hn; exact hsub v (Metric.mem_ball.mpr hn) hw
    have hdist₂ : d w ≤ dist (D.vertexPoint v) (D.vertexPoint w) := by
      by_contra! hn; exact hsub w (Metric.mem_ball.mpr hn) hv
    rw [dist_comm] at hdist₁
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' := Metric.mem_closedBall.mp hx
    have hy' := Metric.mem_closedBall.mp hy
    change dist x (D.vertexPoint v) ≤ d v / 4 at hx'
    change dist x (D.vertexPoint w) ≤ d w / 4 at hy'
    have htri := dist_triangle (D.vertexPoint v) x (D.vertexPoint w)
    rw [dist_comm (D.vertexPoint v) x] at htri
    linarith [hd v,hd w]

/-- A globally compatible system of trimmed arcs, retaining the core
between the last source-ball hit and first target-ball hit. -/
structure BallTrimSystem (D : Drawing G) where
  radius : V → ℝ
  radius_pos : ∀ v, 0 < radius v
  isolated : ∀ v, Disjoint (Metric.closedBall (D.vertexPoint v) (radius v)) (D.trimObstacles v)
  balls_disjoint : ∀ v w, v ≠ w → Disjoint
    (Metric.closedBall (D.vertexPoint v) (radius v))
    (Metric.closedBall (D.vertexPoint w) (radius w))
  lo : Edge G → ℝ
  hi : Edge G → ℝ
  lo_pos : ∀ e, 0 < lo e
  lo_half : ∀ e, lo e < 1/2
  hi_half : ∀ e, 1/2 < hi e
  hi_lt_one : ∀ e, hi e < 1
  lo_sphere : ∀ e, dist ((D.curve e).toFun (lo e)) (D.vertexPoint e.source) = radius e.source
  hi_sphere : ∀ e, dist ((D.curve e).toFun (hi e)) (D.vertexPoint e.target) = radius e.target
  after_lo : ∀ e t, t ∈ Set.Ioc (lo e) 1 →
    radius e.source < dist ((D.curve e).toFun t) (D.vertexPoint e.source)
  before_hi : ∀ e t, t ∈ Set.Ico 0 (hi e) →
    radius e.target < dist ((D.curve e).toFun t) (D.vertexPoint e.target)

theorem Drawing.exists_ballTrimSystem (D : Drawing G) : Nonempty (BallTrimSystem D) := by
  obtain ⟨r,hr,hiso,hdis⟩ := D.exists_disjoint_trim_balls
  have hsrc (e : Edge G) : r e.source < dist (D.curve e).finish (D.curve e).start := by
    rw [D.curve_start,D.curve_finish]
    by_contra! hn
    have hm : D.vertexPoint e.target ∈ D.trimObstacles e.source :=
      Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨e.target,e.source_ne_target.symm⟩,rfl⟩)))
    exact (Set.disjoint_left.mp (hiso e.source)) (Metric.mem_closedBall.mpr hn) hm
  have htgt (e : Edge G) : r e.target < dist (D.curve e).start (D.curve e).finish := by
    rw [D.curve_start,D.curve_finish]
    by_contra! hn
    have hm : D.vertexPoint e.source ∈ D.trimObstacles e.target :=
      Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨e.source,e.source_ne_target⟩,rfl⟩)))
    exact (Set.disjoint_left.mp (hiso e.target)) (Metric.mem_closedBall.mpr hn) hm
  choose l hl hls hafter using fun e => (D.curve e).last_ball_exit (r e.source) (hr _) (hsrc e)
  choose u hu hus hbefore using fun e => (D.curve e).first_ball_entry (r e.target) (hr _) (htgt e)
  have hls' (e : Edge G) : dist ((D.curve e).toFun (l e)) (D.vertexPoint e.source) = r e.source := by
    rw [← D.curve_start]; exact hls e
  have hus' (e : Edge G) : dist ((D.curve e).toFun (u e)) (D.vertexPoint e.target) = r e.target := by
    rw [← D.curve_finish]; exact hus e
  refine ⟨⟨r,hr,hiso,hdis,l,u,fun e => (hl e).1,?_,?_,fun e => (hu e).2,hls',hus',?_,?_⟩⟩
  · intro e
    by_contra! hn
    have hm : (D.curve e).toFun (l e) ∈ D.trimObstacles e.source :=
      Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨e,rfl⟩,l e,⟨hn,(hl e).2.le⟩,rfl⟩))
    exact (Set.disjoint_left.mp (hiso e.source)) (Metric.mem_closedBall.mpr (hls' e).le) hm
  · intro e
    by_contra! hn
    have hm : (D.curve e).toFun (u e) ∈ D.trimObstacles e.target :=
      Or.inr (Set.mem_iUnion.mpr ⟨⟨e,rfl⟩,u e,⟨(hu e).1.le,hn⟩,rfl⟩)
    exact (Set.disjoint_left.mp (hiso e.target)) (Metric.mem_closedBall.mpr (hus' e).le) hm
  · intro e t ht
    rw [← D.curve_start]; exact hafter e t ht
  · intro e t ht
    rw [← D.curve_finish]; exact hbefore e t ht

end PSS.Topology
