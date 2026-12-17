module

public import PSS.Topology.TrimmedSpokeGeometry

@[expose] public section
open unitInterval
noncomputable section
namespace PSS.Topology
variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G}
namespace BallTrimSystem

def coreObstacles (T : BallTrimSystem D) (e : Edge G) : Set Point :=
  (⋃ v : V, {D.vertexPoint v}) ∪
  (⋃ f : {f : Edge G // f ≠ e ∧ ¬ D.Crosses e f},
    T.core f.1 ∪ (⋃ b : Bool, T.spoke f.1 b))

theorem coreObstacles_closed (T : BallTrimSystem D) (e : Edge G) :
    IsClosed (T.coreObstacles e) := by
  unfold coreObstacles
  exact (isClosed_iUnion_of_finite (fun _ => isClosed_singleton)).union
    (isClosed_iUnion_of_finite (fun f : {f : Edge G // f ≠ e ∧ ¬ D.Crosses e f} =>
      (T.core_compact f.1).isClosed.union (isClosed_iUnion_of_finite (fun b : Bool =>
        (closedSegment_compact _ _).isClosed))))

theorem core_disjoint_coreObstacles (T : BallTrimSystem D) (e : Edge G) :
    Disjoint (T.core e) (T.coreObstacles e) := by
  apply Set.disjoint_left.mpr
  intro z hz ho
  rcases ho with ho | ho
  · obtain ⟨v,hv⟩ := Set.mem_iUnion.mp ho
    have he : z = D.vertexPoint v := hv
    exact T.core_disjoint_vertices e v (he ▸ hz)
  · obtain ⟨f,hf⟩ := Set.mem_iUnion.mp ho
    rcases hf with hc | hs
    · exact (Set.disjoint_left.mp (T.core_disjoint_nonCrossing e f.1 f.2.1.symm f.2.2)) hz hc
    · obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hs
      exact (Set.disjoint_left.mp (T.core_disjoint_spoke_nonCrossing e f.1 f.2.1.symm f.2.2 b)) hz hb

theorem exists_core_clearances (T : BallTrimSystem D) :
    ∃ d : Edge G → ℝ, (∀ e, 0 < d e) ∧
      ∀ e, Disjoint (Metric.thickening (d e) (T.core e)) (T.coreObstacles e) := by
  choose d hd hdis using fun e =>
    compact_clearance_tube (T.core_compact e) (T.coreObstacles_closed e)
      (T.core_disjoint_coreObstacles e)
  exact ⟨d,hd,hdis⟩

def allowedRegion (T : BallTrimSystem D) (d : Edge G → ℝ) (e : Edge G) : Set Point :=
  Metric.thickening (d e/2) (T.core e) ∪ (⋃ b : Bool, T.spoke e b)

theorem allowedRegion_vertex (T : BallTrimSystem D) (d : Edge G → ℝ)
    (hd : ∀ e, 0 < d e)
    (hclear : ∀ e, Disjoint (Metric.thickening (d e) (T.core e)) (T.coreObstacles e))
    (e : Edge G) (v : V) (hv₁ : v ≠ e.source) (hv₂ : v ≠ e.target) :
    D.vertexPoint v ∉ T.allowedRegion d e := by
  rintro (h | h)
  · exact (Set.disjoint_left.mp (hclear e))
      (thickening_subset_of_radius_le (show d e/2 ≤ d e by linarith [hd e]) h)
      (Or.inl (Set.mem_iUnion.mpr ⟨v,rfl⟩))
  · obtain ⟨b,hb⟩ := Set.mem_iUnion.mp h
    have hv : v ≠ portVertex e b := by cases b <;> assumption
    have ho : D.vertexPoint v ∈ D.trimObstacles (portVertex e b) :=
      Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨v,hv⟩,rfl⟩)))
    exact (Set.disjoint_left.mp (T.isolated _)) (T.spoke_subset_ball e b hb) ho

theorem core_half_tubes_disjoint (T : BallTrimSystem D) (d : Edge G → ℝ)
    (hclear : ∀ e, Disjoint (Metric.thickening (d e) (T.core e)) (T.coreObstacles e))
    (e f : Edge G) (hne : e ≠ f) (hn : ¬ D.Crosses e f) :
    Disjoint (Metric.thickening (d e/2) (T.core e))
      (Metric.thickening (d f/2) (T.core f)) := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  obtain ⟨x,hx,hzx⟩ := Metric.mem_thickening_iff.mp hz
  obtain ⟨y,hy,hzy⟩ := Metric.mem_thickening_iff.mp hw
  have hxy := dist_triangle y z x
  rw [dist_comm y z] at hxy
  by_cases hle : d f ≤ d e
  · have hy' : y ∈ Metric.thickening (d e) (T.core e) :=
      Metric.mem_thickening_iff.mpr ⟨x,hx,by linarith⟩
    exact (Set.disjoint_left.mp (hclear e)) hy'
      (Or.inr (Set.mem_iUnion.mpr ⟨⟨f,hne.symm,hn⟩,Or.inl hy⟩))
  · have hx' : x ∈ Metric.thickening (d f) (T.core f) :=
      Metric.mem_thickening_iff.mpr ⟨y,hy,by rw [dist_comm]; linarith⟩
    exact (Set.disjoint_left.mp (hclear f)) hx'
      (Or.inr (Set.mem_iUnion.mpr ⟨⟨e,hne,fun h => hn (D.crosses_symm h)⟩,Or.inl hx⟩))

theorem allowedRegion_meet_only_vertices (T : BallTrimSystem D) (d : Edge G → ℝ)
    (hd : ∀ e, 0 < d e)
    (hclear : ∀ e, Disjoint (Metric.thickening (d e) (T.core e)) (T.coreObstacles e))
    (e f : Edge G) (hne : e ≠ f) (hn : ¬ D.Crosses e f)
    {z : Point} (he : z ∈ T.allowedRegion d e) (hf : z ∈ T.allowedRegion d f) :
    ∃ v, z = D.vertexPoint v := by
  rcases he with he | he <;> rcases hf with hf | hf
  · exact False.elim ((Set.disjoint_left.mp (T.core_half_tubes_disjoint d hclear e f hne hn)) he hf)
  · obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hf
    exact False.elim ((Set.disjoint_left.mp (hclear e))
      (thickening_subset_of_radius_le (show d e/2 ≤ d e by linarith [hd e]) he)
      (Or.inr (Set.mem_iUnion.mpr ⟨⟨f,hne.symm,hn⟩,Or.inr (Set.mem_iUnion.mpr ⟨b,hb⟩)⟩)))
  · obtain ⟨b,hb⟩ := Set.mem_iUnion.mp he
    exact False.elim ((Set.disjoint_left.mp (hclear f))
      (thickening_subset_of_radius_le (show d f/2 ≤ d f by linarith [hd f]) hf)
      (Or.inr (Set.mem_iUnion.mpr ⟨⟨e,hne,fun h => hn (D.crosses_symm h)⟩,
        Or.inr (Set.mem_iUnion.mpr ⟨b,hb⟩)⟩)))
  · obtain ⟨b,hb⟩ := Set.mem_iUnion.mp he
    obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hf
    exact T.spoke_nonCrossing_meet_only_vertex e f hne hn b c hb hc

end BallTrimSystem
end PSS.Topology
