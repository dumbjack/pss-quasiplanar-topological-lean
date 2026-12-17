module

public import PSS.Topology.PlacedChainGeometry

@[expose] public section
noncomputable section
namespace PSS.Topology

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} (C : ∀ e, (D.curve e).SimpleChain)

theorem placed_chain_trace_inter_finite (P : ChainNode C → Point)
    (htrip : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → triangleDet (P i) (P j) (P k) ≠ 0)
    (e f : Edge G) (hef : e ≠ f) :
    (indexedChainTrace (P ∘ chainNode C e) (C e).n ∩
      indexedChainTrace (P ∘ chainNode C f) (C f).n).Finite := by
  have hne (g : Edge G) (i : ℕ) (hi : i < (C g).n) :
      chainNode C g i ≠ chainNode C g (i+1) :=
    fun he => (by omega : i ≠ i+1) (chainNode_injective_on C g hi.le (Nat.succ_le_of_lt hi) he)
  let S (i j : ℕ) := closedSegment (P (chainNode C e i)) (P (chainNode C e (i+1))) ∩
    closedSegment (P (chainNode C f j)) (P (chainNode C f (j+1)))
  have hfin : (⋃ i ∈ Set.Iio (C e).n, ⋃ j ∈ Set.Iio (C f).n, S i j).Finite :=
    (Set.finite_Iio _).biUnion (fun i hi => (Set.finite_Iio _).biUnion
      (fun j hj => generic_segments_inter_finite P htrip _ _ _ _
        (hne e i hi) (hne f j hj) (distinct_chain_segments_not_same_nodes C e f hef i j hi hj)))
  apply hfin.subset
  rintro z ⟨⟨i,hi,hz⟩,⟨j,hj,hw⟩⟩
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,
    Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,⟨hz,hw⟩⟩⟩⟩⟩

theorem placed_chain_nonincident_vertex (P : ChainNode C → Point)
    (htrip : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → triangleDet (P i) (P j) (P k) ≠ 0)
    (e : Edge G) (v : V) (hs : v ≠ e.source) (ht : v ≠ e.target) :
    P (Sum.inl v) ∉ indexedChainTrace (P ∘ chainNode C e) (C e).n := by
  rintro ⟨i,hi,hz⟩
  have h1 : chainNode C e i ≠ Sum.inl v := by
    intro he
    rcases (chainNode_eq_vertex_iff C e i hi.le v).mp he with h | h
    · exact hs h.2
    · exact ht h.2
  have h2 : chainNode C e (i+1) ≠ Sum.inl v := by
    intro he
    rcases (chainNode_eq_vertex_iff C e (i+1) (by omega) v).mp he with h | h
    · exact hs h.2
    · exact ht h.2
  have h3 : chainNode C e i ≠ chainNode C e (i+1) :=
    fun he => (by omega : i ≠ i+1) (chainNode_injective_on C e hi.le (Nat.succ_le_of_lt hi) he)
  exact (htrip _ _ _ h3 h2 h1) (triangleDet_zero_of_mem_segment hz)

theorem placed_chain_nonCrossing_meet_at_vertex (P : ChainNode C → Point)
    (htrip : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → triangleDet (P i) (P j) (P k) ≠ 0)
    (hdis : ∀ i j k l, Disjoint (closedSegment (chainNodePoint C i) (chainNodePoint C j))
      (closedSegment (chainNodePoint C k) (chainNodePoint C l)) →
      Disjoint (closedSegment (P i) (P j)) (closedSegment (P k) (P l)))
    (e f : Edge G) (hef : e ≠ f) (hn : ¬ D.Crosses e f) {z : Point}
    (hz : z ∈ indexedChainTrace (P ∘ chainNode C e) (C e).n)
    (hw : z ∈ indexedChainTrace (P ∘ chainNode C f) (C f).n) :
    ∃ v : V, z = P (Sum.inl v) := by
  obtain ⟨i,hi,hz⟩ := hz
  obtain ⟨j,hj,hw⟩ := hw
  let a := chainNode C e i
  let b := chainNode C e (i+1)
  let c := chainNode C f j
  let d := chainNode C f (j+1)
  have hab : a ≠ b := fun he => (by omega : i ≠ i+1) (chainNode_injective_on C e hi.le (Nat.succ_le_of_lt hi) he)
  have hcd : c ≠ d := fun he => (by omega : j ≠ j+1) (chainNode_injective_on C f hj.le (Nat.succ_le_of_lt hj) he)
  have hneq : ¬ ((a=c ∧ b=d) ∨ (a=d ∧ b=c)) :=
    distinct_chain_segments_not_same_nodes C e f hef i j hi hj
  by_cases hc : a=c ∨ a=d ∨ b=c ∨ b=d
  · obtain ⟨l,hl,hl',he⟩ := generic_shared_node_meet P htrip a b c d hab hcd hneq hc hz hw
    rcases hl with hl | hl <;> rcases hl' with hl' | hl'
    · obtain ⟨v,hv,_⟩ := common_chainNode_is_vertex C e f hef i j hi.le hj.le (hl.symm.trans hl')
      exact ⟨v,he.trans (congrArg P (hl.trans hv))⟩
    · obtain ⟨v,hv,_⟩ := common_chainNode_is_vertex C e f hef i (j+1) hi.le (by omega) (hl.symm.trans hl')
      exact ⟨v,he.trans (congrArg P (hl.trans hv))⟩
    · obtain ⟨v,hv,_⟩ := common_chainNode_is_vertex C e f hef (i+1) j (by omega) hj.le (hl.symm.trans hl')
      exact ⟨v,he.trans (congrArg P (hl.trans hv))⟩
    · obtain ⟨v,hv,_⟩ := common_chainNode_is_vertex C e f hef (i+1) (j+1) (by omega) (by omega) (hl.symm.trans hl')
      exact ⟨v,he.trans (congrArg P (hl.trans hv))⟩
  · have hh := noncrossing_segment_disjoint_of_distinct_nodes C e f hef hn i j hi hj
      (fun h => hc (Or.inl h)) (fun h => hc (Or.inr (Or.inl h)))
      (fun h => hc (Or.inr (Or.inr (Or.inl h)))) (fun h => hc (Or.inr (Or.inr (Or.inr h))))
    have hh' : Disjoint (closedSegment (chainNodePoint C a) (chainNodePoint C b))
        (closedSegment (chainNodePoint C c) (chainNodePoint C d)) := by
      dsimp [a,b,c,d]
      rw [chainNodePoint_eq C e i hi.le,chainNodePoint_eq C e (i+1) (by omega),
        chainNodePoint_eq C f j hj.le,chainNodePoint_eq C f (j+1) (by omega)]
      exact hh
    exact False.elim ((Set.disjoint_left.mp (hdis a b c d hh')) hz hw)

/-- Realize the generic placement as a drawing, preserving its exact
chain representation. All pairwise edge intersection sets are finite. -/
theorem exists_placed_generic_drawing (P : ChainNode C → Point)
    (hinj : Function.Injective P)
    (htrip : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → triangleDet (P i) (P j) (P k) ≠ 0)
    (hdis : ∀ i j k l, Disjoint (closedSegment (chainNodePoint C i) (chainNodePoint C j))
      (closedSegment (chainNodePoint C k) (chainNodePoint C l)) →
      Disjoint (closedSegment (P i) (P j)) (closedSegment (P k) (P l))) :
    ∃ D' : Drawing G, (∀ v, D'.vertexPoint v = P (Sum.inl v)) ∧
      (∀ e f, D'.Crosses e f → D.Crosses e f) ∧
      (∀ e, Nonempty (D'.curve e).SimpleChain) ∧
      ∀ e f, e ≠ f → ((D'.curve e).closedTrace ∩ (D'.curve f).closedTrace).Finite := by
  classical
  let f (e : Edge G) := P ∘ chainNode C e
  have hg (e : Edge G) := placed_chain_simple_geometry C P hinj htrip hdis e
  have hpath (e : Edge G) : ∃ γ : Path (f e 0) (f e (C e).n), Function.Injective γ ∧
      Set.range γ = indexedChainTrace (f e) (C e).n :=
    indexed_chain_simple_path _ _ (C e).n_pos (hg e).1 (hg e).2.1 (hg e).2.2
  choose γ hγ htr using hpath
  let a (e : Edge G) := Arc.ofSimplePath (γ e) (hγ e)
  have hA (e : Edge G) : (a e).start = f e 0 := Arc.ofSimplePath_start _ _
  have hB (e : Edge G) : (a e).finish = f e (C e).n := Arc.ofSimplePath_finish _ _
  have htrace (e : Edge G) : (a e).closedTrace = indexedChainTrace (f e) (C e).n :=
    (Arc.ofSimplePath_closedTrace _ _).trans (htr e)
  let D' : Drawing G := {
    vertexPoint := fun v => P (Sum.inl v)
    vertexPoint_injective := fun _ _ h => Sum.inl.inj (hinj h)
    curve := a
    curve_start := fun e => by rw [hA]; simp [f,chainNode_zero]
    curve_finish := fun e => by rw [hB]; simp [f,chainNode_last]
    no_unrelated_vertex := by
      intro e v hs ht t ht' he
      apply placed_chain_nonincident_vertex C P htrip e v hs ht
      rw [← htrace e]
      exact ⟨t,interiorParam_mem ht',he⟩ }
  refine ⟨D',fun _ => rfl,?_,?_,?_⟩
  · intro e g hc
    by_contra hn
    obtain ⟨hne,s,t,hs,ht,he⟩ := hc
    have hm : (a e).toFun s ∈ indexedChainTrace (f e) (C e).n := by
      rw [← htrace e]; exact ⟨s,interiorParam_mem hs,rfl⟩
    have hm' : (a e).toFun s ∈ indexedChainTrace (f g) (C g).n := by
      rw [← htrace g]; exact ⟨t,interiorParam_mem ht,he.symm⟩
    obtain ⟨v,hv⟩ := placed_chain_nonCrossing_meet_at_vertex C P htrip hdis e g hne hn hm hm'
    exact D'.interior_curve_ne_vertex e v s hs hv
  · intro e
    exact ⟨⟨(C e).n,f e,(C e).n_pos,(hA e).symm,(hB e).symm,htrace e,
      (hg e).1,(hg e).2.1,(hg e).2.2⟩⟩
  · intro e g hne
    change ((a e).closedTrace ∩ (a g).closedTrace).Finite
    rw [htrace e,htrace g]
    exact placed_chain_trace_inter_finite C P htrip e g hne

/-- Arbitrary finite topological drawings have simple polygonal
redrawings with no additional crossing pairs and only finitely many
intersection points between each two distinct edges. -/
theorem Drawing.exists_finite_intersection_redrawing (D : Drawing G) :
    ∃ D' : Drawing G, (∀ e f, D'.Crosses e f → D.Crosses e f) ∧
      (∀ e, Nonempty (D'.curve e).SimpleChain) ∧
      ∀ e f, e ≠ f → ((D'.curve e).closedTrace ∩ (D'.curve f).closedTrace).Finite := by
  classical
  obtain ⟨D₀,hv,hC,hcross⟩ := D.exists_simpleChain_redrawing
  let C (e : Edge G) := Classical.choice (hC e)
  obtain ⟨P,_,hinj,htrip,hdis⟩ := exists_generic_segment_perturbation
    (chainNodePoint C) 1 (by norm_num)
  obtain ⟨D',_,hc,hchain,hfin⟩ := exists_placed_generic_drawing C P hinj htrip hdis
  exact ⟨D',fun e f h => hcross e f (hc e f h),hchain,hfin⟩

end PSS.Topology
