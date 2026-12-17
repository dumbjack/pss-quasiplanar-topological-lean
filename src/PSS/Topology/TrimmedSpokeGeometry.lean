module

public import PSS.Topology.VertexBallTrim

@[expose] public section

noncomputable section
namespace PSS.Topology

theorem dist_segmentPoint_left (x y : Point) (t : ℝ) (ht : 0 ≤ t) :
    dist (segmentPoint x y t) x = t * dist y x := by
  rw [dist_eq_norm,dist_eq_norm]
  have he : segmentPoint x y t - x = t • (y-x) := by
    apply Prod.ext <;> simp [segmentPoint] <;> ring
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]

theorem closedSegment_subset_closedBall_of_endpoint {v p : Point} {r : ℝ}
    (h : dist p v = r) (hr : 0 ≤ r) :
    closedSegment v p ⊆ Metric.closedBall v r := by
  rintro z ⟨t,ht,rfl⟩
  rw [Metric.mem_closedBall,dist_segmentPoint_left _ _ _ ht.1,h]
  nlinarith [ht.2]

theorem closedSegment_boundary_eq_endpoint {v p z : Point} {r : ℝ}
    (hr : 0 < r) (hp : dist p v = r) (hz : z ∈ closedSegment v p)
    (hd : r ≤ dist z v) : z = p := by
  obtain ⟨t,ht,rfl⟩ := hz
  rw [dist_segmentPoint_left _ _ _ ht.1,hp] at hd
  have ht1 : t = 1 := by nlinarith [ht.2]
  rw [ht1,segmentPoint_one]

theorem radial_segments_only_center {v p q z : Point} {r : ℝ}
    (hr : 0 < r) (hp : dist p v = r) (hq : dist q v = r)
    (hne : p ≠ q) (hzp : z ∈ closedSegment v p) (hzq : z ∈ closedSegment v q) :
    z = v := by
  obtain ⟨s,hs,hsp⟩ := hzp
  obtain ⟨t,ht,htq⟩ := hzq
  have hd : s*r = t*r := by
    rw [← hp,← dist_segmentPoint_left v p s hs.1,hsp,htq.symm,
      dist_segmentPoint_left _ _ _ ht.1,hq,hp]
  have he : s = t := by nlinarith
  subst t
  by_cases h0 : s = 0
  · subst s; exact hsp.symm.trans (segmentPoint_zero _ _)
  have hpp := congrArg Prod.fst (hsp.trans htq.symm)
  have hpq := congrArg Prod.snd (hsp.trans htq.symm)
  change (1-s)*v.1+s*p.1 = (1-s)*v.1+s*q.1 at hpp
  change (1-s)*v.2+s*p.2 = (1-s)*v.2+s*q.2 at hpq
  have h1 : s*(p.1-q.1) = 0 := by linarith
  have h2 : s*(p.2-q.2) = 0 := by linarith
  exact False.elim (hne (Prod.ext
    (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h0))
    (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h0))))

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G}
namespace BallTrimSystem

def core (T : BallTrimSystem D) (e : Edge G) : Set Point :=
  (D.curve e).toFun '' Set.Icc (T.lo e) (T.hi e)

def port (T : BallTrimSystem D) (e : Edge G) (b : Bool) : Point :=
  (D.curve e).toFun (if b then T.hi e else T.lo e)

def portVertex (e : Edge G) (b : Bool) : V := if b then e.target else e.source

def spoke (T : BallTrimSystem D) (e : Edge G) (b : Bool) : Set Point :=
  closedSegment (D.vertexPoint (portVertex e b)) (T.port e b)

theorem core_compact (T : BallTrimSystem D) (e : Edge G) : IsCompact (T.core e) :=
  isCompact_Icc.image (D.curve e).continuous_toFun

theorem port_mem_core (T : BallTrimSystem D) (e : Edge G) (b : Bool) :
    T.port e b ∈ T.core e := by
  have h := (T.lo_half e).trans (T.hi_half e)
  cases b
  · exact ⟨T.lo e,⟨le_rfl,h.le⟩,rfl⟩
  · exact ⟨T.hi e,⟨h.le,le_rfl⟩,rfl⟩

theorem port_dist (T : BallTrimSystem D) (e : Edge G) (b : Bool) :
    dist (T.port e b) (D.vertexPoint (portVertex e b)) = T.radius (portVertex e b) := by
  cases b
  · exact T.lo_sphere e
  · exact T.hi_sphere e

theorem spoke_subset_ball (T : BallTrimSystem D) (e : Edge G) (b : Bool) :
    T.spoke e b ⊆ Metric.closedBall (D.vertexPoint (portVertex e b)) (T.radius (portVertex e b)) :=
  closedSegment_subset_closedBall_of_endpoint (T.port_dist e b) (T.radius_pos _).le

theorem core_disjoint_nonCrossing (T : BallTrimSystem D) (e f : Edge G)
    (hne : e ≠ f) (hn : ¬ D.Crosses e f) :
    Disjoint (T.core e) (T.core f) := by
  apply (D.trimmed_disjoint_nonCrossing e f hne hn _ _ (T.lo_pos e) (T.hi_lt_one e)).mono_right
  rintro x ⟨t,ht,rfl⟩
  exact ⟨t,⟨(T.lo_pos f).le.trans ht.1,ht.2.trans (T.hi_lt_one f).le⟩,rfl⟩

theorem core_disjoint_vertices (T : BallTrimSystem D) (e : Edge G) (v : V) :
    D.vertexPoint v ∉ T.core e := by
  rintro ⟨t,ht,he⟩
  exact D.interior_curve_ne_vertex e v t
    ⟨(T.lo_pos e).trans_le ht.1,ht.2.trans_lt (T.hi_lt_one e)⟩ he

theorem core_outside_open_ball (T : BallTrimSystem D) (e : Edge G) (v : V)
    {z : Point} (hz : z ∈ T.core e) :
    T.radius v ≤ dist z (D.vertexPoint v) := by
  obtain ⟨t,ht,rfl⟩ := hz
  have htU : t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(T.lo_pos e).le.trans ht.1,ht.2.trans (T.hi_lt_one e).le⟩
  by_cases hv : v = e.source
  · subst v
    rcases eq_or_lt_of_le ht.1 with he | he
    · rw [← he,T.lo_sphere]
    · exact (T.after_lo e t ⟨he,htU.2⟩).le
  by_cases hv' : v = e.target
  · subst v
    rcases eq_or_lt_of_le ht.2 with he | he
    · rw [he,T.hi_sphere]
    · exact (T.before_hi e t ⟨htU.1,he⟩).le
  by_contra! hn
  have hm : (D.curve e).toFun t ∈ D.trimObstacles v :=
    Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨e,hv,hv'⟩,t,htU,rfl⟩)))
  exact (Set.disjoint_left.mp (T.isolated v)) (Metric.mem_closedBall.mpr hn.le) hm

theorem core_disjoint_spoke_nonCrossing (T : BallTrimSystem D) (e f : Edge G)
    (hne : e ≠ f) (hn : ¬ D.Crosses e f) (b : Bool) :
    Disjoint (T.core e) (T.spoke f b) := by
  apply Set.disjoint_left.mpr
  intro z hz hs
  have he := closedSegment_boundary_eq_endpoint (T.radius_pos (portVertex f b))
    (T.port_dist f b) hs (T.core_outside_open_ball e _ hz)
  exact (Set.disjoint_left.mp (T.core_disjoint_nonCrossing e f hne hn)) hz
    (he.symm ▸ T.port_mem_core f b)

theorem spoke_nonCrossing_meet_only_vertex (T : BallTrimSystem D) (e f : Edge G)
    (hne : e ≠ f) (hn : ¬ D.Crosses e f) (b c : Bool)
    {z : Point} (he : z ∈ T.spoke e b) (hf : z ∈ T.spoke f c) :
    ∃ v, z = D.vertexPoint v := by
  by_cases hv : portVertex e b = portVertex f c
  · have hp : T.port e b ≠ T.port f c := by
      intro heq
      exact (Set.disjoint_left.mp (T.core_disjoint_nonCrossing e f hne hn))
        (T.port_mem_core e b) (heq.symm ▸ T.port_mem_core f c)
    have hq := T.port_dist f c
    rw [← hv] at hq
    have hf' : z ∈ closedSegment (D.vertexPoint (portVertex e b)) (T.port f c) := by
      rw [hv]; exact hf
    exact ⟨_,radial_segments_only_center (T.radius_pos _) (T.port_dist e b) hq hp he hf'⟩
  · exact False.elim ((Set.disjoint_left.mp (T.balls_disjoint _ _ hv))
      (T.spoke_subset_ball e b he) (T.spoke_subset_ball f c hf))

end BallTrimSystem
end PSS.Topology
