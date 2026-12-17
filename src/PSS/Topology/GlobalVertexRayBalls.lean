module

public import PSS.Topology.GenericSmallTriangle

@[expose] public section

noncomputable section
namespace PSS.Topology

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable (D : Drawing G) (C : ∀ e, (D.curve e).SimpleChain)

def Drawing.chainVertices : Set Point :=
  ⋃ e : Edge G, (C e).f '' Set.Iic (C e).n

theorem Drawing.chainVertices_finite : (D.chainVertices C).Finite :=
  Set.finite_iUnion (fun e => (Set.finite_Iic _).image _)

theorem Drawing.chainVertex_mem (e : Edge G) (i : ℕ) (hi : i ≤ (C e).n) :
    (C e).f i ∈ D.chainVertices C :=
  Set.mem_iUnion.mpr ⟨e,i,hi,rfl⟩

/-- Segments that are neither the initial segment of an edge from v
nor the terminal segment of an edge to v. -/
def NonRayIndex (v : V) :=
  {p : Σ e : Edge G, Fin (C e).n //
    ¬ (p.1.source = v ∧ p.2.val = 0) ∧
    ¬ (p.1.target = v ∧ p.2.val+1 = (C p.1).n)}

instance (v : V) : Finite (NonRayIndex D C v) := by
  unfold NonRayIndex
  infer_instance

def Drawing.nonRayTrace (v : V) : Set Point :=
  ⋃ p : NonRayIndex D C v,
    closedSegment ((C p.val.1).f p.val.2.val) ((C p.val.1).f (p.val.2.val+1))

theorem Drawing.nonRayTrace_closed (v : V) : IsClosed (D.nonRayTrace C v) :=
  isClosed_iUnion_of_finite (fun p : NonRayIndex D C v => (closedSegment_compact _ _).isClosed)

theorem Drawing.vertex_notMem_nonRayTrace (v : V) :
    D.vertexPoint v ∉ D.nonRayTrace C v := by
  intro hm
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hm
  let e := p.val.1
  let i := p.val.2.val
  have hi : i < (C e).n := p.val.2.isLt
  change D.vertexPoint v ∈ closedSegment ((C e).f i) ((C e).f (i+1)) at hp
  by_cases hs : e.source = v
  · have hi0 : 0 < i := Nat.pos_of_ne_zero (fun he => p.property.1 ⟨hs,he⟩)
    have he : (D.curve e).start = D.vertexPoint v :=
      (D.curve_start e).trans (congrArg D.vertexPoint hs)
    exact (C e).start_notMem_later_segment i hi0 hi (he.symm ▸ hp)
  by_cases ht : e.target = v
  · have hil : i+1 < (C e).n :=
      lt_of_le_of_ne (by omega) (fun he => p.property.2 ⟨ht,he⟩)
    have he : (D.curve e).finish = D.vertexPoint v :=
      (D.curve_finish e).trans (congrArg D.vertexPoint ht)
    exact (C e).finish_notMem_earlier_segment i hil (he.symm ▸ hp)
  · apply D.vertex_notMem_nonincident_trace v e (Ne.symm hs) (Ne.symm ht)
    rw [(C e).trace_eq]
    exact ⟨i,hi,hp⟩

def Drawing.rayObstacles (v : V) : Set Point :=
  D.nonRayTrace C v ∪ (D.chainVertices C \ {D.vertexPoint v})

theorem Drawing.rayObstacles_closed (v : V) : IsClosed (D.rayObstacles C v) :=
  (D.nonRayTrace_closed C v).union ((D.chainVertices_finite C).subset (show D.chainVertices C \ {D.vertexPoint v} ⊆ D.chainVertices C from fun _ h => h.1)).isClosed

theorem Drawing.vertex_notMem_rayObstacles (v : V) :
    D.vertexPoint v ∉ D.rayObstacles C v := by
  rintro (h | h)
  · exact D.vertex_notMem_nonRayTrace C v h
  · exact h.2 rfl

structure VertexRayBalls where
  r : V → ℝ
  pos : ∀ v, 0 < r v
  trim : ∀ v, Disjoint (Metric.closedBall (D.vertexPoint v) (r v)) (D.trimObstacles v)
  rays : ∀ v, Disjoint (Metric.closedBall (D.vertexPoint v) (r v)) (D.rayObstacles C v)
  disjoint : ∀ v w, v ≠ w → Disjoint
    (Metric.closedBall (D.vertexPoint v) (r v)) (Metric.closedBall (D.vertexPoint w) (r w))

theorem Drawing.exists_vertexRayBalls : Nonempty (VertexRayBalls D C) := by
  obtain ⟨r,hr,ht,hd⟩ := D.exists_disjoint_trim_balls
  have h (v : V) : ∃ d > 0, Metric.ball (D.vertexPoint v) d ⊆ (D.rayObstacles C v)ᶜ :=
    Metric.isOpen_iff.mp (D.rayObstacles_closed C v).isOpen_compl _ (D.vertex_notMem_rayObstacles C v)
  choose d hd' hsub using h
  let R : V → ℝ := fun v => min (r v) (d v/2)
  have hR (v : V) : R v ≤ r v := min_le_left _ _
  have hsubR (v : V) : Metric.closedBall (D.vertexPoint v) (R v) ⊆ Metric.closedBall (D.vertexPoint v) (r v) :=
    fun _ hz => Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hz).trans (hR v))
  refine ⟨⟨R,fun v => lt_min (hr v) (div_pos (hd' v) (by norm_num)),fun v => (ht v).mono_left (hsubR v),?_,?_⟩⟩
  · intro v
    apply Set.disjoint_left.mpr
    intro z hz ho
    have hle : R v ≤ d v/2 := min_le_right _ _
    exact hsub v (Metric.mem_ball.mpr (by linarith [Metric.mem_closedBall.mp hz,hd' v])) ho
  · intro v w hn
    exact (hd v w hn).mono (hsubR v) (hsubR w)

namespace VertexRayBalls
variable {D C}

theorem only_initial_segment (T : VertexRayBalls D C) (e : Edge G) {z : Point}
    (hz : z ∈ (D.curve e).closedTrace)
    (hb : z ∈ Metric.closedBall (D.vertexPoint e.source) (T.r e.source)) :
    z ∈ closedSegment ((C e).f 0) ((C e).f 1) := by
  rw [(C e).trace_eq] at hz
  obtain ⟨i,hi,hm⟩ := hz
  by_cases he : i=0
  · subst i; exact hm
  · let hidx : NonRayIndex D C e.source :=
      ⟨⟨e,⟨i,hi⟩⟩,fun h => he h.2,fun h => e.source_ne_target h.1.symm⟩
    have ho : z ∈ D.rayObstacles C e.source :=
      Or.inl (Set.mem_iUnion.mpr ⟨hidx,hm⟩)
    exact False.elim ((Set.disjoint_left.mp (T.rays _)) hb ho)

theorem only_terminal_segment (T : VertexRayBalls D C) (e : Edge G) {z : Point}
    (hz : z ∈ (D.curve e).closedTrace)
    (hb : z ∈ Metric.closedBall (D.vertexPoint e.target) (T.r e.target)) :
    z ∈ closedSegment ((C e).f ((C e).n-1)) ((C e).f (C e).n) := by
  rw [(C e).trace_eq] at hz
  obtain ⟨i,hi,hm⟩ := hz
  by_cases he : i+1=(C e).n
  · have he' : i=(C e).n-1 := by omega
    rw [← he',← he]
    exact hm
  · let hidx : NonRayIndex D C e.target :=
      ⟨⟨e,⟨i,hi⟩⟩,fun h => e.source_ne_target h.1,fun h => he h.2⟩
    have ho : z ∈ D.rayObstacles C e.target :=
      Or.inl (Set.mem_iUnion.mpr ⟨hidx,hm⟩)
    exact False.elim ((Set.disjoint_left.mp (T.rays _)) hb ho)

theorem chainVertex_outside (T : VertexRayBalls D C) (v : V) (e : Edge G)
    (i : ℕ) (hi : i ≤ (C e).n) (hn : (C e).f i ≠ D.vertexPoint v) :
    (C e).f i ∉ Metric.closedBall (D.vertexPoint v) (T.r v) := by
  intro hm
  exact (Set.disjoint_left.mp (T.rays v)) hm
    (Or.inr ⟨D.chainVertex_mem C e i hi,hn⟩)

end VertexRayBalls
end PSS.Topology
