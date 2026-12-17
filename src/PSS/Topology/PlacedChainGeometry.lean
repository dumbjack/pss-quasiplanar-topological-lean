module

public import PSS.Topology.ChainNodeLabels

@[expose] public section
noncomputable section
namespace PSS.Topology

theorem segment_inter_finite_of_noncollinear {A B C D : Point}
    (hC : triangleDet A B C ≠ 0) :
    (closedSegment A B ∩ closedSegment C D).Finite := by
  apply Set.Subsingleton.finite
  intro z hz w hw
  obtain ⟨s,hs,he⟩ := hz.2
  obtain ⟨t,ht,hf⟩ := hw.2
  have h1 := triangleDet_zero_of_mem_segment hz.1
  have h2 := triangleDet_zero_of_mem_segment hw.1
  rw [← he,triangleDet_segmentPoint_affine] at h1
  rw [← hf,triangleDet_segmentPoint_affine] at h2
  have hn : triangleDet A B D - triangleDet A B C ≠ 0 := by
    intro hh
    have heq := sub_eq_zero.mp hh
    rw [heq] at h1
    apply hC
    linarith
  have hst : (s-t)*(triangleDet A B D-triangleDet A B C)=0 := by linarith
  have hst' : s=t := sub_eq_zero.mp ((mul_eq_zero.mp hst).resolve_right hn)
  exact he.symm.trans (hst' ▸ hf)

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} (C : ∀ e, (D.curve e).SimpleChain)

theorem two_common_chain_nodes_impossible (e f : Edge G) (hne : e ≠ f)
    (i j u v : ℕ) (hi : i ≤ (C e).n) (hj : j ≤ (C e).n)
    (hu : u ≤ (C f).n) (hv : v ≤ (C f).n) (hij : i ≠ j)
    (h1 : chainNode C e i = chainNode C f u)
    (h2 : chainNode C e j = chainNode C f v) : False := by
  obtain ⟨x,hx,hx'⟩ := common_chainNode_is_vertex C e f hne i u hi hu h1
  obtain ⟨y,hy,hy'⟩ := common_chainNode_is_vertex C e f hne j v hj hv h2
  have hxy : x ≠ y := by
    intro he
    apply hij
    exact chainNode_injective_on C e hi hj (hx.trans (he ▸ hy).symm)
  have he : (x=e.source ∨ x=e.target) :=
    ((chainNode_eq_vertex_iff C e i hi x).mp hx).imp And.right And.right
  have he' : (y=e.source ∨ y=e.target) :=
    ((chainNode_eq_vertex_iff C e j hj y).mp hy).imp And.right And.right
  have hf : (x=f.source ∨ x=f.target) :=
    ((chainNode_eq_vertex_iff C f u hu x).mp hx').imp And.right And.right
  have hf' : (y=f.source ∨ y=f.target) :=
    ((chainNode_eq_vertex_iff C f v hv y).mp hy').imp And.right And.right
  apply hne
  rcases he with h | h <;> rcases he' with h' | h'
  · exact False.elim (hxy (h.trans h'.symm))
  · subst x; subst y
    exact edge_eq_of_both_endpoints e f (hf.imp Eq.symm Eq.symm) (hf'.imp Eq.symm Eq.symm)
  · subst x; subst y
    exact edge_eq_of_both_endpoints e f (hf'.imp Eq.symm Eq.symm) (hf.imp Eq.symm Eq.symm)
  · exact False.elim (hxy (h.trans h'.symm))

/-- For distinct graph edges, any two of their individual labelled
segments have at most one common node. -/
theorem distinct_chain_segments_not_same_nodes (e f : Edge G) (hne : e ≠ f)
    (i j : ℕ) (hi : i < (C e).n) (hj : j < (C f).n) :
    ¬ ((chainNode C e i = chainNode C f j ∧ chainNode C e (i+1) = chainNode C f (j+1)) ∨
      (chainNode C e i = chainNode C f (j+1) ∧ chainNode C e (i+1) = chainNode C f j)) := by
  rintro (h | h)
  · exact two_common_chain_nodes_impossible C e f hne i (i+1) j (j+1)
      hi.le (by omega) hj.le (by omega) (by omega) h.1 h.2
  · exact two_common_chain_nodes_impossible C e f hne i (i+1) (j+1) j
      hi.le (by omega) (by omega) hj.le (by omega) h.1 h.2

theorem generic_segments_inter_finite {I : Type*} (P : I → Point)
    (htrip : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → triangleDet (P i) (P j) (P k) ≠ 0)
    (a b c d : I) (hab : a ≠ b) (hcd : c ≠ d)
    (hneq : ¬ ((a=c ∧ b=d) ∨ (a=d ∧ b=c))) :
    (closedSegment (P a) (P b) ∩ closedSegment (P c) (P d)).Finite := by
  classical
  by_cases hca : c=a
  · subst c
    have hdb : d ≠ b := fun h => hneq (Or.inl ⟨rfl,h.symm⟩)
    rw [closedSegment_symm (P a) (P d)]
    exact segment_inter_finite_of_noncollinear (htrip a b d hab hdb.symm hcd)
  · by_cases hcb : c=b
    · subst c
      have hda : d ≠ a := fun h => hneq (Or.inr ⟨h.symm,rfl⟩)
      rw [closedSegment_symm (P b) (P d)]
      exact segment_inter_finite_of_noncollinear (htrip a b d hab hcd hda.symm)
    · exact segment_inter_finite_of_noncollinear (htrip a b c hab (Ne.symm hcb) (Ne.symm hca))

theorem generic_shared_node_meet {I : Type*} (P : I → Point)
    (htrip : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → triangleDet (P i) (P j) (P k) ≠ 0)
    (a b c d : I) (hab : a ≠ b) (hcd : c ≠ d)
    (hneq : ¬ ((a=c ∧ b=d) ∨ (a=d ∧ b=c)))
    (hcommon : a=c ∨ a=d ∨ b=c ∨ b=d)
    {z : Point} (hz : z ∈ closedSegment (P a) (P b))
    (hw : z ∈ closedSegment (P c) (P d)) :
    ∃ i, (i=a ∨ i=b) ∧ (i=c ∨ i=d) ∧ z = P i := by
  rcases hcommon with h | h | h | h
  · subst c
    have hbd : b ≠ d := fun h => hneq (Or.inl ⟨rfl,h⟩)
    exact ⟨a,Or.inl rfl,Or.inl rfl,shared_endpoint_segment_meet (htrip a b d hab hbd hcd) hz hw⟩
  · subst d
    have hbc : b ≠ c := fun h => hneq (Or.inr ⟨rfl,h⟩)
    rw [closedSegment_symm] at hw
    exact ⟨a,Or.inl rfl,Or.inr rfl,shared_endpoint_segment_meet (htrip a b c hab hbc hcd.symm) hz hw⟩
  · subst c
    have had : a ≠ d := fun h => hneq (Or.inr ⟨h,rfl⟩)
    rw [closedSegment_symm] at hz
    exact ⟨b,Or.inr rfl,Or.inl rfl,shared_endpoint_segment_meet (htrip b a d hab.symm had hcd) hz hw⟩
  · subst d
    have hac : a ≠ c := fun h => hneq (Or.inl ⟨h,rfl⟩)
    rw [closedSegment_symm] at hz hw
    exact ⟨b,Or.inr rfl,Or.inr rfl,shared_endpoint_segment_meet (htrip b a c hab.symm hac hcd.symm) hz hw⟩

/-- Given a globally generic placement of chain nodes preserving all
previously disjoint segment pairs, each new chain is simple. -/
theorem placed_chain_simple_geometry (P : ChainNode C → Point)
    (hinj : Function.Injective P)
    (htrip : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → triangleDet (P i) (P j) (P k) ≠ 0)
    (hdis : ∀ i j k l, Disjoint (closedSegment (chainNodePoint C i) (chainNodePoint C j))
        (closedSegment (chainNodePoint C k) (chainNodePoint C l)) →
        Disjoint (closedSegment (P i) (P j)) (closedSegment (P k) (P l)))
    (e : Edge G) :
    let f := P ∘ chainNode C e
    (∀ i < (C e).n, f i ≠ f (i+1)) ∧
    (∀ i j, i+1 < j → j < (C e).n →
      Disjoint (closedSegment (f i) (f (i+1))) (closedSegment (f j) (f (j+1)))) ∧
    (∀ i, i+1 < (C e).n → ∀ z ∈ closedSegment (f i) (f (i+1)),
      z ∈ closedSegment (f (i+1)) (f (i+2)) → z = f (i+1)) := by
  have hne (i j : ℕ) (hi : i ≤ (C e).n) (hj : j ≤ (C e).n) (h : i ≠ j) :
      chainNode C e i ≠ chainNode C e j :=
    fun he => h (chainNode_injective_on C e hi hj he)
  refine ⟨?_,?_,?_⟩
  · intro i hi he
    exact hne i (i+1) hi.le (by omega) (by omega) (hinj he)
  · intro i j hij hj
    apply hdis
    rw [chainNodePoint_eq C e i (by omega),chainNodePoint_eq C e (i+1) (by omega),
      chainNodePoint_eq C e j hj.le,chainNodePoint_eq C e (j+1) (by omega)]
    exact (C e).nonadjacent i j hij hj
  · intro i hi z hz hw
    change z ∈ closedSegment (P (chainNode C e i)) (P (chainNode C e (i+1))) at hz
    change z ∈ closedSegment (P (chainNode C e (i+1))) (P (chainNode C e (i+2))) at hw
    rw [closedSegment_symm] at hz
    exact shared_endpoint_segment_meet
      (htrip _ _ _ (hne (i+1) i (by omega) (by omega) (by omega))
        (hne i (i+2) (by omega) (by omega) (by omega))
        (hne (i+1) (i+2) (by omega) (by omega) (by omega))) hz hw

end PSS.Topology
