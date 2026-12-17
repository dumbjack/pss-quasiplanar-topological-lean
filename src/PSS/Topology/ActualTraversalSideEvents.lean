module

public import PSS.Topology.ActualDistinctSideTraversal
public import PSS.Topology.MeshSideEventFamilies

@[expose] public section

noncomputable section
namespace PSS.Topology

theorem segmentArc_start (A B : Point) (h : A ≠ B) :
    (segmentArc A B h).start = A := Arc.ofSimplePath_start _ _

theorem segmentArc_finish (A B : Point) (h : A ≠ B) :
    (segmentArc A B h).finish = B := Arc.ofSimplePath_finish _ _

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)

theorem meshSideArc_trace (M : Set (Set Point))
    (hsub : M ⊆ T.candidateSegments) (s : M) (d : Fin 2) :
    (T.meshSideArc M hsub s d).closedTrace = s.val := by
  let a := T.meshSideEndpoints M hsub s
  by_cases hd : d.val = 0
  · simp only [meshSideArc,hd,if_true]
    exact (segmentArc_closedTrace _ _ _).trans a.segment_eq.symm
  · simp only [meshSideArc,hd,if_false]
    exact (segmentArc_closedTrace _ _ _).trans ((closedSegment_symm _ _).trans a.segment_eq.symm)

theorem meshSideArc_endpoints (M : Set (Set Point))
    (hsub : M ⊆ T.candidateSegments) (s : M) (d : Fin 2) :
    (T.meshSideArc M hsub s d).start ∈ Set.range T.corner ∧
      (T.meshSideArc M hsub s d).finish ∈ Set.range T.corner := by
  let a := T.meshSideEndpoints M hsub s
  by_cases hd : d.val = 0
  · simp only [meshSideArc,hd,if_true,segmentArc_start,segmentArc_finish]
    exact ⟨⟨a.i,rfl⟩,⟨a.j,rfl⟩⟩
  · simp only [meshSideArc,hd,if_false,segmentArc_start,segmentArc_finish]
    exact ⟨⟨a.j,rfl⟩,⟨a.i,rfl⟩⟩

theorem unique_mesh_side_of_hit (M : Set (Set Point))
    (hcompat : M.Pairwise T.sideCompatibility) {z : Point}
    (hz : z ∈ meshCuts M) (hn : z ∉ Set.range T.corner) :
    ∃! s : M, z ∈ s.val := by
  obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hz
  refine ⟨s,hs,?_⟩
  intro t ht
  by_contra hne
  exact hn (hcompat t.property s.property (fun he => hne (Subtype.ext he)) ⟨ht,hs⟩)

theorem exists_unique_meshSideEvent
    (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (X : FiniteCutDrawing G (meshCuts M)) (s : M) (d : Fin 2)
    (e : Edge G) (t : ℝ) (ht : IsInteriorParam t)
    (hz : (X.val.curve e).toFun t ∈ s.val)
    (hn : (X.val.curve e).toFun t ∉ Set.range T.corner) :
    ∃! x : CutIntersectionEvent (T.meshSideArc M hsub s d) (X.val.curve e),
      x.edgeParam = t := by
  let cut := T.meshSideArc M hsub s d
  have hm : (X.val.curve e).toFun t ∈ cut.closedTrace := by
    rw [T.meshSideArc_trace M hsub s d]; exact hz
  obtain ⟨u,hu,he⟩ := hm
  have hend := T.meshSideArc_endpoints M hsub s d
  have hui : IsInteriorParam u := by
    refine ⟨lt_of_le_of_ne hu.1 ?_,lt_of_le_of_ne hu.2 ?_⟩
    · intro h
      apply hn
      rw [← he,← h]
      exact hend.1
    · intro h
      apply hn
      rw [← he,h]
      exact hend.2
  let x : CutIntersectionEvent cut (X.val.curve e) := ⟨u,t,hui,ht,he⟩
  refine ⟨x,rfl,?_⟩
  intro y hy
  have hp : y.cutParam = u := cut.injective_on_unit
    (interiorParam_mem y.cutParam_interior) hu (by rw [y.point_eq,hy]; exact he.symm)
  cases y
  simp_all [x]

theorem OrderedCutTraversal.unique_side_event {M : Set (Set Point)}
    (hB : T.boundarySegments ⊆ M) (hsub : M ⊆ T.candidateSegments)
    (hcompat : M.Pairwise T.sideCompatibility)
    (X : FiniteCutDrawing G (meshCuts M)) (hv : X.val.vertexPoint = D.vertexPoint)
    (hg : X.val.CutGermSubset D (meshCuts M)) (hF : D.chainVertices C ⊆ F)
    {e : Edge G} (W : T.OrderedCutTraversal M X.val e)
    (i : Fin (W.m+2)) :
    ∃! s : M, ∀ d : Fin 2,
      ∃! x : CutIntersectionEvent (T.meshSideArc M hsub s d) (X.val.curve e),
        x.edgeParam = W.param i := by
  have hh := W.hit i
  have hn := T.normalized_corner_avoid M hB hsub hv hg hF e _ (interiorParam_mem hh.1)
  obtain ⟨s,hs,hsu⟩ := T.unique_mesh_side_of_hit M hcompat hh.2 hn
  refine ⟨s,fun d => T.exists_unique_meshSideEvent M hsub X s d e _ hh.1 hs hn,?_⟩
  intro s' hs'
  obtain ⟨x,hx,_⟩ := hs' 0
  apply hsu
  have hm : (X.val.curve e).toFun (W.param i) ∈
      (T.meshSideArc M hsub s' 0).closedTrace :=
    ⟨x.cutParam,interiorParam_mem x.cutParam_interior,hx ▸ x.point_eq⟩
  rwa [T.meshSideArc_trace M hsub s' 0] at hm

end GenericTriangleSystem
end PSS.Topology
