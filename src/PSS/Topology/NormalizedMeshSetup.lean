module

public import PSS.Topology.FiniteIntersectionRedrawing
public import PSS.Topology.FiniteCutEventOrder

@[expose] public section

noncomputable section
namespace PSS.Topology

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

def Drawing.pairIntersectionPoints (D : Drawing G) : Set Point :=
  ⋃ p : {p : Edge G × Edge G // p.1 ≠ p.2},
    (D.curve p.val.1).closedTrace ∩ (D.curve p.val.2).closedTrace

theorem Drawing.pairIntersectionPoints_finite (D : Drawing G)
    (hf : ∀ e f, e ≠ f → ((D.curve e).closedTrace ∩ (D.curve f).closedTrace).Finite) :
    D.pairIntersectionPoints.Finite :=
  Set.finite_iUnion (fun p => hf p.val.1 p.val.2 p.property)

def Drawing.meshForbiddenPoints (D : Drawing G) (C : ∀ e, (D.curve e).SimpleChain) : Set Point :=
  D.chainVertices C ∪ D.pairIntersectionPoints

theorem Drawing.meshForbiddenPoints_finite (D : Drawing G)
    (C : ∀ e, (D.curve e).SimpleChain)
    (hf : ∀ e f, e ≠ f → ((D.curve e).closedTrace ∩ (D.curve f).closedTrace).Finite) :
    (D.meshForbiddenPoints C).Finite :=
  (D.chainVertices_finite C).union (D.pairIntersectionPoints_finite hf)

/-- A cut set has no common hit by two distinct graph edges. -/
def Drawing.NoCoincidentCutHits (D : Drawing G) (K : Set Point) : Prop :=
  ∀ e f, e ≠ f → ∀ s ∈ (D.curve e).cutHitParams K,
    ∀ t ∈ (D.curve f).cutHitParams K, (D.curve e).toFun s ≠ (D.curve f).toFun t

theorem Drawing.noCoincidentCutHits_of_avoid_intersections (D : Drawing G)
    (K : Set Point) (hK : Disjoint K D.pairIntersectionPoints) :
    D.NoCoincidentCutHits K := by
  intro e f hne s hs t ht heq
  apply (Set.disjoint_left.mp hK) hs.2
  exact Set.mem_iUnion.mpr ⟨⟨(e,f),hne⟩,
    ⟨⟨s,interiorParam_mem hs.1,rfl⟩,⟨t,interiorParam_mem ht.1,heq.symm⟩⟩⟩

theorem Drawing.noCoincidentCutHits_subset {D : Drawing G} {K L : Set Point}
    (h : D.NoCoincidentCutHits K) (hsub : L ⊆ K) : D.NoCoincidentCutHits L := by
  intro e f hne s hs t ht he
  exact h e f hne s ⟨hs.1,hsub hs.2⟩ t ⟨ht.1,hsub ht.2⟩ he

theorem Drawing.noCoincidentCutHits_preserved {D' D : Drawing G} {K : Set Point}
    (hg : D'.CutGermSubset D K) (h : D.NoCoincidentCutHits K) :
    D'.NoCoincidentCutHits K := by
  intro e f hne s hs t ht heq
  obtain ⟨ε,hε,he⟩ := hg e s hs
  obtain ⟨δ,hδ,hf⟩ := hg f t ht
  have he' := he s ⟨by linarith,by linarith⟩
  have hf' := hf t ⟨by linarith,by linarith⟩
  exact h e f hne s (Drawing.cutGermSubset_event_subset hg e hs)
    t (Drawing.cutGermSubset_event_subset hg f ht) (he'.symm.trans (heq.trans hf'))

namespace GenericTriangleSystem
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
variable (T : GenericTriangleSystem D C F)

theorem candidate_segment_avoids_forbidden {s : Set Point} (hs : s ∈ T.candidateSegments) :
    Disjoint s F := by
  obtain ⟨⟨i,j,hne,rfl⟩,hsub⟩ := hs
  apply Set.disjoint_left.mpr
  intro z hz hF
  exact (T.lines_generic i j hne z hF) (triangleDet_zero_of_mem_segment hz)

theorem meshCuts_avoid_forbidden (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments) :
    Disjoint (meshCuts M) F := by
  apply Set.disjoint_left.mpr
  intro z hz hF
  obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hz
  exact (Set.disjoint_left.mp (T.candidate_segment_avoids_forbidden (hsub s.property))) hs hF

theorem noCoincidentCutHits (M : Set (Set Point)) (hsub : M ⊆ T.candidateSegments)
    (hF : D.pairIntersectionPoints ⊆ F) :
    D.NoCoincidentCutHits (meshCuts M) :=
  D.noCoincidentCutHits_of_avoid_intersections _ ((T.meshCuts_avoid_forbidden M hsub).mono_right hF)

/-- Full pre-triangulation setup from an arbitrary finite drawing:
a generic polygonal redrawing, globally compatible inner and outer
triangles, maximal admissible mesh, and a cut-minimal redrawing
with no repeated-side return or coincident cut events. The maximal
mesh is not yet asserted to cover the region by triangular faces. -/
theorem Drawing.exists_normalized_maximal_mesh (D₀ : Drawing G) :
    ∃ D : Drawing G, ∃ C : ∀ e, (D.curve e).SimpleChain,
      ∃ T : GenericTriangleSystem D C (D.meshForbiddenPoints C),
      ∃ M : Set (Set Point),
        T.boundarySegments ⊆ M ∧ M ⊆ T.candidateSegments ∧ M.Finite ∧
        M.Pairwise T.sideCompatibility ∧
        (∀ s ∈ T.candidateSegments, s ∉ M →
          ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner) ∧
        (∀ e f, D.Crosses e f → D₀.Crosses e f) ∧
        ∃ X : FiniteCutDrawing G (meshCuts M),
          X.val.vertexPoint = D.vertexPoint ∧
          (∀ e f, X.val.Crosses e f → D₀.Crosses e f) ∧
          X.val.CutGermSubset D (meshCuts M) ∧
          X.val.NoCoincidentCutHits (meshCuts M) ∧
          ∀ q : T.MeshTriangleSide M,
            IsEmpty (SideReturn X.val (closedSegment (T.corner q.i) (T.corner q.j))
              (openTriangle (T.corner q.i) (T.corner q.j) (T.corner q.k))) := by
  classical
  obtain ⟨D,hcross,hC,hfin⟩ := D₀.exists_finite_intersection_redrawing
  let C (e : Edge G) := Classical.choice (hC e)
  obtain ⟨T⟩ := D.exists_genericTriangleSystem C (D.meshForbiddenPoints C)
    (D.meshForbiddenPoints_finite C hfin)
  obtain ⟨M,hB,hU,hM,hcompat,hmax⟩ := T.exists_maximal_mesh_segments
  obtain ⟨X,hv,hc,hg,hr⟩ := T.no_returns_on_mesh (fun _ h => Or.inl h) M hM hU hcompat
  have hno := T.noCoincidentCutHits M hU (fun _ h => Or.inr h)
  exact ⟨D,C,T,M,hB,hU,hM,hcompat,hmax,hcross,X,hv,
    fun e f h => hcross e f (hc e f h),hg,Drawing.noCoincidentCutHits_preserved hg hno,hr⟩

end GenericTriangleSystem
end PSS.Topology
