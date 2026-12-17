module

public import PSS.Topology.MaximalMeshSegments

@[expose] public section
noncomputable section
namespace PSS.Topology

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)

theorem vertex_notMem_meshRegion (v : V) : D.vertexPoint v ∉ T.meshRegion := by
  intro h
  exact h.2 (Set.mem_iUnion.mpr ⟨v,T.center_inside v⟩)

theorem candidate_segment_closed {s : Set Point} (hs : s ∈ T.candidateSegments) :
    IsClosed s := by
  obtain ⟨⟨i,j,hij,rfl⟩,hsub⟩ := hs
  exact (closedSegment_compact _ _).isClosed

theorem third_corner_exists (i j : Option V × Fin 3) :
    ∃ k : Option V × Fin 3, j ≠ k ∧ i ≠ k := by
  let a : Option V × Fin 3 := (none,0)
  let b : Option V × Fin 3 := (none,1)
  let c : Option V × Fin 3 := (none,2)
  have hab : a ≠ b := corner0_ne_corner1 none
  have hbc : b ≠ c := corner1_ne_corner2 none
  have hca : c ≠ a := corner2_ne_corner0 none
  by_cases ha : j ≠ a ∧ i ≠ a
  · exact ⟨a,ha⟩
  by_cases hb : j ≠ b ∧ i ≠ b
  · exact ⟨b,hb⟩
  have ha' : j = a ∨ i = a := by
    by_cases h : j = a
    · exact Or.inl h
    · exact Or.inr (by by_contra hi; exact ha ⟨h,hi⟩)
  have hb' : j = b ∨ i = b := by
    by_cases h : j = b
    · exact Or.inl h
    · exact Or.inr (by by_contra hi; exact hb ⟨h,hi⟩)
  rcases ha' with ha | ha <;> rcases hb' with hb | hb
  · exact False.elim (hab (ha.symm.trans hb))
  · exact ⟨c,fun h => hca (h.symm.trans ha),fun h => hbc (hb.symm.trans h)⟩
  · exact ⟨c,fun h => hbc (hb.symm.trans h),fun h => hca (h.symm.trans ha)⟩
  · exact False.elim (hab (ha.symm.trans hb))

theorem candidate_segment_cutHits_finite (hF : D.chainVertices C ⊆ F)
    {s : Set Point} (hs : s ∈ T.candidateSegments) (e : Edge G) :
    ((D.curve e).cutHitParams s).Finite := by
  obtain ⟨⟨i,j,hij,rfl⟩,hsub⟩ := hs
  obtain ⟨k,hjk,hik⟩ := third_corner_exists i j
  exact T.candidate_segment_finite hF i j k hij hjk hik e

/-- A generic corner lying on a candidate segment must be one of
its two endpoints. -/
theorem corner_mem_segment_iff (i j k : Option V × Fin 3) (hij : i ≠ j) :
    T.corner k ∈ closedSegment (T.corner i) (T.corner j) ↔ k=i ∨ k=j := by
  constructor
  · intro h
    by_contra! hn
    exact (T.triples_generic i j k hij hn.2.symm hn.1.symm) (triangleDet_zero_of_mem_segment h)
  · rintro (rfl | rfl)
    · exact closedSegment_left _ _
    · exact closedSegment_right _ _

theorem interior_segment_notMem_corners (i j : Option V × Fin 3) (hij : i ≠ j)
    {z : Point} (hz : z ∈ closedSegment (T.corner i) (T.corner j))
    (hi : z ≠ T.corner i) (hj : z ≠ T.corner j) :
    z ∉ Set.range T.corner := by
  rintro ⟨k,rfl⟩
  rcases (T.corner_mem_segment_iff i j k hij).mp hz with h | h
  · exact hi (congrArg T.corner h)
  · exact hj (congrArg T.corner h)

def meshCuts (M : Set (Set Point)) : Set Point := ⋃ s : M, s.val

def remainingCuts (M : Set (Set Point)) (s : Set Point) : Set Point :=
  ⋃ t : {t : M // t.val ≠ s}, t.val.val

theorem meshCuts_eq_side_union (M : Set (Set Point)) {s : Set Point} (hs : s ∈ M) :
    meshCuts M = s ∪ remainingCuts M s := by
  ext z
  constructor
  · intro hz
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hz
    by_cases he : t.val = s
    · exact Or.inl (he ▸ ht)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨t,he⟩,ht⟩)
  · rintro (hz | hz)
    · exact Set.mem_iUnion.mpr ⟨⟨s,hs⟩,hz⟩
    · obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hz
      exact Set.mem_iUnion.mpr ⟨t.val,ht⟩

theorem remainingCuts_closed (M : Set (Set Point)) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (s : Set Point) : IsClosed (remainingCuts M s) := by
  letI : Finite M := hM
  exact isClosed_iUnion_of_finite (fun t : {t : M // t.val ≠ s} =>
    T.candidate_segment_closed (hsub t.val.property))

theorem meshCuts_finite (hF : D.chainVertices C ⊆ F) (M : Set (Set Point)) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (e : Edge G) :
    ((D.curve e).cutHitParams (meshCuts M)).Finite := by
  letI : Finite M := hM
  unfold meshCuts
  rw [Arc.cutHits_iUnion]
  exact Set.finite_iUnion (fun s : M => T.candidate_segment_cutHits_finite hF (hsub s.property) e)

theorem relative_interior_disjoint_remainingCuts (M : Set (Set Point))
    (hcompat : M.Pairwise T.sideCompatibility)
    (i j : Option V × Fin 3) (hij : i ≠ j)
    (hs : closedSegment (T.corner i) (T.corner j) ∈ M)
    {z : Point} (hz : z ∈ closedSegment (T.corner i) (T.corner j))
    (hi : z ≠ T.corner i) (hj : z ≠ T.corner j) :
    z ∉ remainingCuts M (closedSegment (T.corner i) (T.corner j)) := by
  intro hm
  obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hm
  have hc := hcompat hs t.val.property t.property.symm
  exact T.interior_segment_notMem_corners i j hij hz hi hj (hc ⟨hz,ht⟩)

/-- An oriented side of a prospective face in a geometric segment
system. Only containment of its triangle interior in the holed region
is required; the entire mesh need not already cover the region. -/
structure MeshTriangleSide (M : Set (Set Point)) where
  i : Option V × Fin 3
  j : Option V × Fin 3
  k : Option V × Fin 3
  ij : i ≠ j
  jk : j ≠ k
  ik : i ≠ k
  side_mem : closedSegment (T.corner i) (T.corner j) ∈ M
  inside_region : openTriangle (T.corner i) (T.corner j) (T.corner k) ⊆ T.meshRegion

/-- All geometric conditions of the lune normalization follow from
the generic triangle system and any finite compatible segment mesh.
Actual triangular face coverage remains a separate theorem. -/
theorem no_returns_on_mesh (hF : D.chainVertices C ⊆ F)
    (M : Set (Set Point)) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility) :
    ∃ X : FiniteCutDrawing G (meshCuts M),
      X.val.vertexPoint = D.vertexPoint ∧
      (∀ e g, X.val.Crosses e g → D.Crosses e g) ∧
      X.val.CutGermSubset D (meshCuts M) ∧
      ∀ q : T.MeshTriangleSide M,
        IsEmpty (SideReturn X.val (closedSegment (T.corner q.i) (T.corner q.j))
          (openTriangle (T.corner q.i) (T.corner q.j) (T.corner q.k))) := by
  let P := T.MeshTriangleSide M
  let A : P → Point := fun q => T.corner q.i
  let B : P → Point := fun q => T.corner q.j
  let H : P → Point := fun q => T.corner q.k
  apply no_geometric_triangle_returns D (meshCuts M) (T.meshCuts_finite hF M hM hsub)
    P A B H (fun q => T.triples_generic q.i q.j q.k q.ij q.jk q.ik)
    (fun q => remainingCuts M (closedSegment (A q) (B q)))
    (fun q => T.remainingCuts_closed M hM hsub _)
    (fun q => meshCuts_eq_side_union M q.side_mem)
    (fun q z hz hi hj => T.relative_interior_disjoint_remainingCuts M hcompat q.i q.j q.ij q.side_mem hz hi hj)
    ?_ ?_ ?_ (fun q => T.candidate_segment_transverse hF q.i q.j q.k q.ij q.jk q.ik)
  · intro q e t ht hm
    have hh : (D.curve e).toFun t ∈ (D.curve e).closedTrace := ⟨t,interiorParam_mem ht,rfl⟩
    exact ⟨fun he => T.corner_notMem_trace hF q.i e (by change (D.curve e).toFun t = T.corner q.i at he; exact he ▸ hh),
      fun he => T.corner_notMem_trace hF q.j e (by change (D.curve e).toFun t = T.corner q.j at he; exact he ▸ hh)⟩
  · intro q v hm
    exact T.vertex_notMem_meshRegion v ( (hsub q.side_mem).2 hm)
  · intro q v hm
    exact T.vertex_notMem_meshRegion v (q.inside_region hm)

end GenericTriangleSystem
end PSS.Topology
