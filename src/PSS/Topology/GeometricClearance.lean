module

public import PSS.Topology.GlobalTraceCharging
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

noncomputable section
namespace PSS.Topology

def Arc.closedTrace (a : Arc) : Set Point := a.toFun '' Set.Icc (0:ℝ) 1

theorem Arc.closedTrace_compact (a : Arc) : IsCompact a.closedTrace :=
  isCompact_Icc.image a.continuous_toFun

theorem Arc.closedTrace_closed (a : Arc) : IsClosed a.closedTrace :=
  a.closedTrace_compact.isClosed

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

theorem Drawing.vertex_notMem_nonincident_trace (D : Drawing G) (v : V)
    (e : Edge G) (hs : v ≠ e.source) (ht : v ≠ e.target) :
    D.vertexPoint v ∉ (D.curve e).closedTrace := by
  rintro ⟨t,htm,he⟩
  rcases eq_or_lt_of_le htm.1 with h0 | h0
  · have h : D.vertexPoint e.source = D.vertexPoint v :=
      (D.curve_start e).symm.trans (by simpa [Arc.start,← h0] using he)
    exact hs (D.vertexPoint_injective h).symm
  rcases eq_or_lt_of_le htm.2 with h1 | h1
  · have h : D.vertexPoint e.target = D.vertexPoint v :=
      (D.curve_finish e).symm.trans (by simpa [Arc.finish,h1] using he)
    exact ht (D.vertexPoint_injective h).symm
  exact D.interior_curve_ne_vertex e v t ⟨h0,h1⟩ he

/-- A compact obstruction set for a small vertex neighborhood:
all other vertices and all nonincident closed edge traces. -/
def Drawing.vertexObstacles (D : Drawing G) (v : V) : Set Point :=
  (⋃ w : {w : V // w ≠ v}, {D.vertexPoint w.1}) ∪
  (⋃ e : {e : Edge G // v ≠ e.source ∧ v ≠ e.target}, (D.curve e.1).closedTrace)

theorem Drawing.vertexObstacles_closed (D : Drawing G) (v : V) :
    IsClosed (D.vertexObstacles v) := by
  unfold Drawing.vertexObstacles
  exact (isClosed_iUnion_of_finite (fun _ => isClosed_singleton)).union
    (isClosed_iUnion_of_finite (fun e => (D.curve e.1).closedTrace_closed))

theorem Drawing.vertex_notMem_obstacles (D : Drawing G) (v : V) :
    D.vertexPoint v ∉ D.vertexObstacles v := by
  intro h
  rcases h with h | h
  · obtain ⟨w,hw⟩ := Set.mem_iUnion.mp h
    exact w.2 (D.vertexPoint_injective (Set.mem_singleton_iff.mp hw)).symm
  · obtain ⟨e,he⟩ := Set.mem_iUnion.mp h
    exact D.vertex_notMem_nonincident_trace v e.1 e.2.1 e.2.2 he

/-- A positive-radius closed ball about each vertex misses every
nonincident arc and every other vertex. -/
theorem Drawing.exists_vertex_isolating_ball (D : Drawing G) (v : V) :
    ∃ r : ℝ, 0 < r ∧
      (∀ w : V, w ≠ v → D.vertexPoint w ∉ Metric.closedBall (D.vertexPoint v) r) ∧
      (∀ e : Edge G, v ≠ e.source → v ≠ e.target →
        Disjoint (Metric.closedBall (D.vertexPoint v) r) (D.curve e).closedTrace) := by
  have hopen := (D.vertexObstacles_closed v).isOpen_compl
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hopen (D.vertexPoint v)
    (D.vertex_notMem_obstacles v)
  have hs : Metric.closedBall (D.vertexPoint v) (r/2) ⊆ (D.vertexObstacles v)ᶜ := by
    intro x hx
    apply hsub
    rw [Metric.mem_ball]
    have h := Metric.mem_closedBall.mp hx
    linarith
  refine ⟨r/2,by positivity,?_,?_⟩
  · intro w hw hm
    have ho : D.vertexPoint w ∈ D.vertexObstacles v :=
      Or.inl (Set.mem_iUnion.mpr ⟨⟨w,hw⟩,rfl⟩)
    exact hs hm ho
  · intro e he₀ he₁
    apply Set.disjoint_left.mpr
    intro x hx he
    exact hs hx (Or.inr (Set.mem_iUnion.mpr ⟨⟨e,he₀,he₁⟩,he⟩))

/-- A trimmed interior subarc is disjoint from the entire closed trace
of every distinct edge that does not cross the original edge. -/
theorem Drawing.trimmed_disjoint_nonCrossing (D : Drawing G) (e f : Edge G)
    (hne : e ≠ f) (hn : ¬ D.Crosses e f)
    (u v : ℝ) (hu : 0 < u) (hv : v < 1) :
    Disjoint ((D.curve e).toFun '' Set.Icc u v) (D.curve f).closedTrace := by
  apply Set.disjoint_left.mpr
  rintro x ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
  have hsI : IsInteriorParam s := ⟨hu.trans_le hs.1,hs.2.trans_lt hv⟩
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · have hh : (D.curve e).toFun s = D.vertexPoint f.source := by
      rw [← he,← h0]
      exact D.curve_start f
    exact D.interior_curve_ne_vertex e f.source s hsI hh
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · have hh : (D.curve e).toFun s = D.vertexPoint f.target := by
      rw [← he,h1]
      exact D.curve_finish f
    exact D.interior_curve_ne_vertex e f.target s hsI hh
  exact hn ⟨hne,⟨s,t,hsI,⟨h0,h1⟩,he.symm⟩⟩

def Drawing.nonCrossingObstacles (D : Drawing G) (e : Edge G) : Set Point :=
  (⋃ f : {f : Edge G // f ≠ e ∧ ¬ D.Crosses e f}, (D.curve f.1).closedTrace) ∪
  (⋃ v : V, {D.vertexPoint v})

theorem Drawing.nonCrossingObstacles_closed (D : Drawing G) (e : Edge G) :
    IsClosed (D.nonCrossingObstacles e) := by
  unfold Drawing.nonCrossingObstacles
  exact (isClosed_iUnion_of_finite (fun f : {f : Edge G // f ≠ e ∧ ¬ D.Crosses e f} => (D.curve f.1).closedTrace_closed)).union
    (isClosed_iUnion_of_finite (fun _ => isClosed_singleton))

theorem Drawing.trimmed_disjoint_obstacles (D : Drawing G) (e : Edge G)
    (u v : ℝ) (hu : 0 < u) (hv : v < 1) :
    Disjoint ((D.curve e).toFun '' Set.Icc u v) (D.nonCrossingObstacles e) := by
  apply Set.disjoint_left.mpr
  intro x hx hh
  rcases hh with hh | hh
  · obtain ⟨f,hf⟩ := Set.mem_iUnion.mp hh
    exact (Set.disjoint_left.mp
      (D.trimmed_disjoint_nonCrossing e f.1 f.2.1.symm f.2.2 u v hu hv)) hx hf
  · obtain ⟨w,hw⟩ := Set.mem_iUnion.mp hh
    obtain ⟨s,hs,he⟩ := hx
    exact D.interior_curve_ne_vertex e w s
      ⟨hu.trans_le hs.1,hs.2.trans_lt hv⟩ (he.trans (Set.mem_singleton_iff.mp hw))

/-- Uniform positive clearance for an interior piece of an edge, against
all vertices and the traces of all other noncrossing edges. -/
theorem Drawing.exists_safe_trimmed_tube (D : Drawing G) (e : Edge G)
    (u v : ℝ) (hu : 0 < u) (hv : v < 1) :
    ∃ r : ℝ, 0 < r ∧
      Disjoint (Metric.thickening r ((D.curve e).toFun '' Set.Icc u v))
        (D.nonCrossingObstacles e) := by
  obtain ⟨r,hr,hsep⟩ := Metric.exists_pos_forall_lt_edist
    (isCompact_Icc.image (D.curve e).continuous_toFun)
    (D.nonCrossingObstacles_closed e) (D.trimmed_disjoint_obstacles e u v hu hv)
  refine ⟨r,hr,Set.disjoint_left.mpr ?_⟩
  intro x hx ho
  obtain ⟨z,hz,hd⟩ := Metric.mem_thickening_iff.mp hx
  have h := hsep z hz x ho
  rw [edist_dist,dist_comm z x] at h
  exact (not_lt_of_ge (show ENNReal.ofReal (dist x z) ≤ ENNReal.ofReal r from
    ENNReal.ofReal_le_ofReal hd.le)) (by simpa using h)


/-- Interior surgery supported in a safe tube introduces no crossing
with any distinct edge that previously did not cross. The replacement
must itself be a valid simple arc; this theorem does not construct it. -/
theorem Drawing.safe_replacement_no_new_cross (D : Drawing G) (e f : Edge G)
    (hne : f ≠ e) (hn : ¬ D.Crosses e f)
    (b : Arc) (u v r : ℝ)
    (hsafe : Disjoint (Metric.thickening r ((D.curve e).toFun '' Set.Icc u v))
      (D.nonCrossingObstacles e))
    (hout : ∀ t, IsInteriorParam t → t ∉ Set.Icc u v → b.toFun t = (D.curve e).toFun t)
    (hin : ∀ t ∈ Set.Icc u v, b.toFun t ∈ Metric.thickening r ((D.curve e).toFun '' Set.Icc u v)) :
    ¬ InteriorMeet b (D.curve f) := by
  rintro ⟨s,t,hs,ht,he⟩
  by_cases hm : s ∈ Set.Icc u v
  · have ho : b.toFun s ∈ D.nonCrossingObstacles e :=
      Or.inl (Set.mem_iUnion.mpr ⟨⟨f,hne,hn⟩,t,interiorParam_mem ht,he.symm⟩)
    exact (Set.disjoint_left.mp hsafe) (hin s hm) ho
  · exact hn ⟨hne.symm,⟨s,t,hs,ht,(hout s hs hm).symm.trans he⟩⟩

/-- The same tube prevents the replacement from going through any vertex. -/
theorem Drawing.safe_replacement_avoids_vertices (D : Drawing G) (e : Edge G)
    (b : Arc) (u v r : ℝ)
    (hsafe : Disjoint (Metric.thickening r ((D.curve e).toFun '' Set.Icc u v))
      (D.nonCrossingObstacles e))
    (hout : ∀ t, IsInteriorParam t → t ∉ Set.Icc u v → b.toFun t = (D.curve e).toFun t)
    (hin : ∀ t ∈ Set.Icc u v, b.toFun t ∈ Metric.thickening r ((D.curve e).toFun '' Set.Icc u v))
    (w : V) (s : ℝ) (hs : IsInteriorParam s) :
    b.toFun s ≠ D.vertexPoint w := by
  intro he
  by_cases hm : s ∈ Set.Icc u v
  · have ho : b.toFun s ∈ D.nonCrossingObstacles e :=
      Or.inr (Set.mem_iUnion.mpr ⟨w,Set.mem_singleton_iff.mpr he⟩)
    exact (Set.disjoint_left.mp hsafe) (hin s hm) ho
  · exact D.interior_curve_ne_vertex e w s hs ((hout s hs hm).symm.trans he)

/-- Replace one curve by a safe simple arc with the same endpoints.
All crossing pairs of the new drawing already occurred in the old one. -/
theorem Drawing.exists_safe_redrawing (D : Drawing G) (e : Edge G)
    (b : Arc) (u v r : ℝ)
    (hb0 : b.start = (D.curve e).start)
    (hb1 : b.finish = (D.curve e).finish)
    (hsafe : Disjoint (Metric.thickening r ((D.curve e).toFun '' Set.Icc u v))
      (D.nonCrossingObstacles e))
    (hout : ∀ t, IsInteriorParam t → t ∉ Set.Icc u v → b.toFun t = (D.curve e).toFun t)
    (hin : ∀ t ∈ Set.Icc u v, b.toFun t ∈ Metric.thickening r ((D.curve e).toFun '' Set.Icc u v)) :
    ∃ D' : Drawing G, D'.vertexPoint = D.vertexPoint ∧ D'.curve e = b ∧
      (∀ f, f ≠ e → D'.curve f = D.curve f) ∧
      (∀ f g, D'.Crosses f g → D.Crosses f g) := by
  classical
  let c : Edge G → Arc := fun f => if f = e then b else D.curve f
  let D' : Drawing G := {
    vertexPoint := D.vertexPoint
    vertexPoint_injective := D.vertexPoint_injective
    curve := c
    curve_start := by
      intro f
      by_cases h : f = e
      · subst f
        simpa [c,hb0] using D.curve_start e
      · simpa [c,h] using D.curve_start f
    curve_finish := by
      intro f
      by_cases h : f = e
      · subst f
        simpa [c,hb1] using D.curve_finish e
      · simpa [c,h] using D.curve_finish f
    no_unrelated_vertex := by
      intro f w hw₁ hw₂ t ht
      by_cases h : f = e
      · subst f
        simpa [c] using D.safe_replacement_avoids_vertices e b u v r hsafe hout hin w t ht
      · simpa [c,h] using D.no_unrelated_vertex f w hw₁ hw₂ t ht }
  have hc : D'.curve e = b := by simp [D',c]
  have hother (f : Edge G) (hf : f ≠ e) : D'.curve f = D.curve f := by simp [D',c,hf]
  have hfirst (f : Edge G) (hf : f ≠ e) (h : D'.Crosses e f) : D.Crosses e f := by
    by_contra hn
    have hm := h.2
    rw [hc,hother f hf] at hm
    exact D.safe_replacement_no_new_cross e f hf hn b u v r hsafe hout hin hm
  refine ⟨D',rfl,hc,hother,?_⟩
  intro f g h
  by_cases hf : f = e
  · subst f
    exact hfirst g h.1.symm h
  by_cases hg : g = e
  · subst g
    exact D.crosses_symm (hfirst f hf (D'.crosses_symm h))
  have hm := h.2
  rw [hother f hf,hother g hg] at hm
  exact ⟨h.1,hm⟩

theorem Drawing.quasiplanar_of_crossing_subset (D D' : Drawing G) (k : ℕ)
    (h : ∀ e f, D'.Crosses e f → D.Crosses e f)
    (hQ : D.IsKQuasiplanar k) : D'.IsKQuasiplanar k := by
  refine ⟨hQ.1,?_⟩
  rintro ⟨f,hf,hcross⟩
  exact hQ.2 ⟨f,hf,fun i j hij => h _ _ (hcross i j hij)⟩

end PSS.Topology
