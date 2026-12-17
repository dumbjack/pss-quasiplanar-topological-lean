module

public import PSS.Topology.ActualMiddleTraversal

@[expose] public section
noncomputable section
namespace PSS.Topology
variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)
variable {D' : Drawing G}

structure OrderedCutTraversal (M : Set (Set Point)) (D' : Drawing G) (e : Edge G) where
  m : ℕ
  param : Fin (m+2) ↪o ℝ
  complete : Set.range param = (D'.curve e).cutHitParams (meshCuts M)
  source_boundary : (D'.curve e).toFun (param 0) ∈
    triangleBoundary (T.A (some e.source)) (T.B (some e.source)) (T.H (some e.source))
  target_boundary : (D'.curve e).toFun (param (Fin.last (m+1))) ∈
    triangleBoundary (T.A (some e.target)) (T.B (some e.target)) (T.H (some e.target))
  middle : ∀ u ∈ Set.Icc (param 0) (param (Fin.last (m+1))),
    (D'.curve e).toFun u ∈ T.meshRegion

namespace OrderedCutTraversal
variable {T} {M : Set (Set Point)} {e : Edge G} (W : T.OrderedCutTraversal M D' e)

theorem hit (i : Fin (W.m+2)) :
    W.param i ∈ (D'.curve e).cutHitParams (meshCuts M) :=
  W.complete ▸ ⟨i,rfl⟩

theorem gap_cut_free (i : Fin (W.m+1)) :
    ∀ u ∈ Set.Ioo (W.param i.castSucc) (W.param i.succ),
      (D'.curve e).toFun u ∉ meshCuts M := by
  intro u hu hm
  have hti : IsInteriorParam u :=
    ⟨(W.hit i.castSucc).1.1.trans hu.1,hu.2.trans (W.hit i.succ).1.2⟩
  obtain ⟨j,hj⟩ : u ∈ Set.range W.param := W.complete.symm ▸ ⟨hti,hm⟩
  have h1 : i.castSucc < j := W.param.lt_iff_lt.mp (hj.symm ▸ hu.1)
  have h2 : j < i.succ := W.param.lt_iff_lt.mp (hj.symm ▸ hu.2)
  have h1' : i.val < j.val := h1
  have h2' : j.val < i.val+1 := h2
  omega

theorem gap_region (i : Fin (W.m+1)) :
    ∀ u ∈ Set.Ioo (W.param i.castSucc) (W.param i.succ),
      (D'.curve e).toFun u ∈ T.meshRegion := by
  intro u hu
  exact W.middle u ⟨(W.param.monotone (Fin.zero_le _)).trans hu.1.le,
    hu.2.le.trans (W.param.monotone (Fin.le_last _))⟩

end OrderedCutTraversal

theorem exists_orderedCutTraversal (M : Set (Set Point)) (hB : T.boundarySegments ⊆ M)
    (hsub : M ⊆ T.candidateSegments) (X : FiniteCutDrawing G (meshCuts M))
    (hv : X.val.vertexPoint = D.vertexPoint)
    (hg : X.val.CutGermSubset D (meshCuts M)) (hF : D.chainVertices C ⊆ F)
    (e : Edge G) :
    Nonempty (T.OrderedCutTraversal M X.val e) := by
  obtain ⟨s,t,hs,hst,ht,hsb,htb,hreg,hcut⟩ :=
    T.normalized_middle_traversal M hB hsub hv hg hF e
  let K := (X.property e).toFinset
  have hsK : s ∈ K := (X.property e).mem_toFinset.mpr
    ⟨⟨hs,hst.trans ht⟩,T.triangleBoundary_subset_meshCuts M hB (some e.source) hsb⟩
  have htK : t ∈ K := (X.property e).mem_toFinset.mpr
    ⟨⟨hs.trans hst,ht⟩,T.triangleBoundary_subset_meshCuts M hB (some e.target) htb⟩
  have hcard : 1 < K.card := Finset.one_lt_card.mpr ⟨s,hsK,t,htK,hst.ne⟩
  let m := K.card-2
  have hm : K.card = m+2 := by dsimp [m]; omega
  let f := K.orderEmbOfFin hm
  have hrange : Set.range f = (X.val.curve e).cutHitParams (meshCuts M) :=
    (Finset.range_orderEmbOfFin K hm).trans (X.property e).coe_toFinset
  have hmin : f 0 = s := by
    have h0 := (hcut _ ((X.property e).mem_toFinset.mp (Finset.orderEmbOfFin_mem K hm 0))).1
    obtain ⟨j,hj⟩ : s ∈ Set.range f := hrange.symm ▸ (X.property e).mem_toFinset.mp hsK
    exact le_antisymm (hj ▸ f.monotone (Fin.zero_le j)) h0
  have hmax : f (Fin.last (m+1)) = t := by
    have h1 := (hcut _ ((X.property e).mem_toFinset.mp (Finset.orderEmbOfFin_mem K hm (Fin.last (m+1))))).2
    obtain ⟨j,hj⟩ : t ∈ Set.range f := hrange.symm ▸ (X.property e).mem_toFinset.mp htK
    exact le_antisymm h1 (hj ▸ f.monotone (Fin.le_last j))
  refine ⟨⟨m,f,hrange,?_,?_,?_⟩⟩
  · rw [hmin]; exact hsb
  · rw [hmax]; exact htb
  · intro u hu
    rw [hmin,hmax] at hu
    exact hreg u hu

/-- Consecutive actual cut events lie on one genuine empty face.
Their endpoints lie on its boundary, and all intervening parameters
lie strictly inside. -/
theorem OrderedCutTraversal.gap_face {M : Set (Set Point)} {e : Edge G}
    (W : T.OrderedCutTraversal M D' e)
    (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner)
    (i : Fin (W.m+1)) :
    ∃ a b c : Corner (V := V),
      T.EmptyFace M a b c ∧
      openTriangle (T.corner a) (T.corner b) (T.corner c) ⊆ T.meshRegion ∧
      (D'.curve e).toFun (W.param i.castSucc) ∈ triangleBoundary (T.corner a) (T.corner b) (T.corner c) ∧
      (D'.curve e).toFun (W.param i.succ) ∈ triangleBoundary (T.corner a) (T.corner b) (T.corner c) ∧
      ∀ u ∈ Set.Ioo (W.param i.castSucc) (W.param i.succ),
        (D'.curve e).toFun u ∈ openTriangle (T.corner a) (T.corner b) (T.corner c) := by
  have hab := W.param.strictMono (Fin.castSucc_lt_succ (i:=i))
  obtain ⟨a,b,c,hd,hface,hreg,hopen,hclosed⟩ :=
    T.cut_free_interval_face M hB hM hsub hcompat hmax e _ _ hab (W.gap_region i) (W.gap_cut_free i)
  have hnot (j : Fin (W.m+2)) : (D'.curve e).toFun (W.param j) ∉ openTriangle (T.corner a) (T.corner b) (T.corner c) := by
    intro h
    obtain ⟨s,hs⟩ := Set.mem_iUnion.mp (W.hit j).2
    exact (Set.disjoint_left.mp (hface.2.2.2.2 _ s.property)) hs h
  have hL := hclosed _ ⟨le_rfl,hab.le⟩
  have hR := hclosed _ ⟨hab.le,le_rfl⟩
  refine ⟨a,b,c,hface,hreg,?_,?_,hopen⟩
  · unfold triangleBoundary
    rw [← closedTriangle_diff_openTriangle _ _ _ hd.ne']
    exact ⟨hL,hnot i.castSucc⟩
  · unfold triangleBoundary
    rw [← closedTriangle_diff_openTriangle _ _ _ hd.ne']
    exact ⟨hR,hnot i.succ⟩

end GenericTriangleSystem
end PSS.Topology
