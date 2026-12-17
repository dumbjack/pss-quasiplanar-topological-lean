module

public import PSS.Topology.FiniteLineGenericity

@[expose] public section

noncomputable section
namespace PSS.Topology

/-- Finite simple segment chain with its actual endpoints and exact trace. -/
structure Arc.SimpleChain (a : Arc) where
  n : ℕ
  f : ℕ → Point
  n_pos : 0 < n
  start_eq : f 0 = a.start
  finish_eq : f n = a.finish
  trace_eq : a.closedTrace = indexedChainTrace f n
  nondegenerate : ∀ i < n, f i ≠ f (i+1)
  nonadjacent : ∀ i j, i+1 < j → j < n →
    Disjoint (closedSegment (f i) (f (i+1))) (closedSegment (f j) (f (j+1)))
  adjacent : ∀ i, i+1 < n → ∀ p ∈ closedSegment (f i) (f (i+1)),
    p ∈ closedSegment (f (i+1)) (f (i+2)) → p = f (i+1)

namespace Arc.SimpleChain

variable {a : Arc}

theorem start_notMem_later_segment (C : a.SimpleChain) (i : ℕ)
    (hi : 0 < i) (hin : i < C.n) :
    a.start ∉ closedSegment (C.f i) (C.f (i+1)) := by
  intro hm
  have h0 : C.f 0 ∈ closedSegment (C.f 0) (C.f 1) := closedSegment_left _ _
  have hm' : C.f 0 ∈ closedSegment (C.f i) (C.f (i+1)) := C.start_eq.symm ▸ hm
  by_cases he : i = 1
  · subst i
    have hh := C.adjacent 0 (by omega) (C.f 0) h0 hm'
    exact C.nondegenerate 0 C.n_pos hh
  · exact (Set.disjoint_left.mp (C.nonadjacent 0 i (by omega) hin)) h0 hm'

theorem finish_notMem_earlier_segment (C : a.SimpleChain) (i : ℕ)
    (hi : i+1 < C.n) :
    a.finish ∉ closedSegment (C.f i) (C.f (i+1)) := by
  intro hm
  let j := C.n-1
  have hj : j+1 = C.n := by dsimp [j]; omega
  have hlast : C.f C.n ∈ closedSegment (C.f j) (C.f (j+1)) := by
    rw [← hj]
    exact closedSegment_right _ _
  have hm' : C.f C.n ∈ closedSegment (C.f i) (C.f (i+1)) := C.finish_eq.symm ▸ hm
  by_cases he : i+1 = j
  · have hh := C.adjacent i hi (C.f C.n) hm' (by
      have h₂ : i+2 = j+1 := by omega
      rw [he,h₂]; exact hlast)
    have hh' : C.f j = C.f (j+1) := by rw [hj,← he]; exact hh.symm
    exact C.nondegenerate j (by omega) hh'
  · exact (Set.disjoint_left.mp (C.nonadjacent i j (by omega) (by omega))) hm' hlast

theorem exists_start_ray_ball (C : a.SimpleChain) :
    ∃ r > 0, ∀ z ∈ a.closedTrace, z ∈ Metric.closedBall a.start r →
      z ∈ closedSegment (C.f 0) (C.f 1) := by
  let B := ⋃ i : {i : ℕ // 0 < i ∧ i < C.n},
    closedSegment (C.f i.val) (C.f (i.val+1))
  have hfinite : ({i : ℕ | 0 < i ∧ i < C.n} : Set ℕ).Finite :=
    (Set.finite_Iio C.n).subset (fun _ hi => hi.2)
  letI : Finite {i : ℕ // 0 < i ∧ i < C.n} := hfinite
  have hB : IsClosed B := isClosed_iUnion_of_finite (fun i =>
    (closedSegment_compact (C.f i.val) (C.f (i.val+1))).isClosed)
  have hn : a.start ∉ B := by
    intro he
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp he
    exact C.start_notMem_later_segment i.val i.property.1 i.property.2 hi
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hB.isOpen_compl a.start hn
  refine ⟨r/2,by positivity,?_⟩
  intro z hz hb
  rw [C.trace_eq] at hz
  obtain ⟨i,hi,hm⟩ := hz
  by_cases he : i = 0
  · subst i; exact hm
  · have hmem : z ∈ B := Set.mem_iUnion.mpr ⟨⟨i,by omega,hi⟩,hm⟩
    have hdist := Metric.mem_closedBall.mp hb
    exact False.elim (hsub (Metric.mem_ball.mpr (by linarith)) hmem)

theorem exists_finish_ray_ball (C : a.SimpleChain) :
    ∃ r > 0, ∀ z ∈ a.closedTrace, z ∈ Metric.closedBall a.finish r →
      z ∈ closedSegment (C.f (C.n-1)) (C.f C.n) := by
  let B := ⋃ i : {i : ℕ // i+1 < C.n},
    closedSegment (C.f i.val) (C.f (i.val+1))
  have hfinite : ({i : ℕ | i+1 < C.n} : Set ℕ).Finite :=
    (Set.finite_Iio C.n).subset (fun i hi => by change i+1 < C.n at hi; change i < C.n; omega)
  letI : Finite {i : ℕ // i+1 < C.n} := hfinite
  have hB : IsClosed B := isClosed_iUnion_of_finite (fun i =>
    (closedSegment_compact (C.f i.val) (C.f (i.val+1))).isClosed)
  have hn : a.finish ∉ B := by
    intro he
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp he
    exact C.finish_notMem_earlier_segment i.val i.property hi
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hB.isOpen_compl a.finish hn
  refine ⟨r/2,by positivity,?_⟩
  intro z hz hb
  rw [C.trace_eq] at hz
  obtain ⟨i,hi,hm⟩ := hz
  by_cases he : i+1 = C.n
  · have hi' : i = C.n-1 := by omega
    rw [← hi',← he]
    exact hm
  · have hmem : z ∈ B := Set.mem_iUnion.mpr ⟨⟨i,by omega⟩,hm⟩
    have hdist := Metric.mem_closedBall.mp hb
    exact False.elim (hsub (Metric.mem_ball.mpr (by linarith)) hmem)

end Arc.SimpleChain

/-- Strengthened version of the simple-polygonal-path existence theorem,
retaining the exact combinatorial simplicity certificate. -/
theorem exists_simple_chain_arc {S : Set Point} {x y : Point}
    (hne : x ≠ y) (hex : ∃ n, PolygonalIn S x y n) :
    ∃ a : Arc, a.start = x ∧ a.finish = y ∧ Nonempty a.SimpleChain ∧ a.closedTrace ⊆ S := by
  obtain ⟨n,f,hf0,hfn,hs,hnon,hdis,hadj⟩ := exists_minimal_indexed_chain hex
  have hn : 0 < n := by
    by_contra! hh
    have he : n = 0 := by omega
    subst n
    exact hne (hf0.symm.trans hfn)
  obtain ⟨γ,hγ,htrace⟩ := indexed_chain_simple_path f n hn hnon hdis hadj
  let a := Arc.ofSimplePath γ hγ
  have hA := Arc.ofSimplePath_start γ hγ
  have hB := Arc.ofSimplePath_finish γ hγ
  have htr := (Arc.ofSimplePath_closedTrace γ hγ).trans htrace
  refine ⟨a,hA.trans hf0,hB.trans hfn,⟨⟨n,f,hn,hA.symm,hB.symm,htr,hnon,hdis,hadj⟩⟩,?_⟩
  rw [htr]
  rintro z ⟨i,hi,hz⟩
  exact hs i hi hz


variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
theorem Drawing.exists_simpleChain_redrawing (D : Drawing G) :
    ∃ D' : Drawing G, D'.vertexPoint = D.vertexPoint ∧
      (∀ e, Nonempty (D'.curve e).SimpleChain) ∧
      (∀ e f, D'.Crosses e f → D.Crosses e f) := by
  obtain ⟨T⟩ := D.exists_ballTrimSystem
  obtain ⟨d,hd,hclear⟩ := T.exists_core_clearances
  choose a ha0 ha1 hpoly hsub using fun e => exists_simple_chain_arc (fun he => e.source_ne_target (D.vertexPoint_injective he)) (T.exists_allowed_polygonal_walk d hd e)
  let D' : Drawing G := {
    vertexPoint := D.vertexPoint
    vertexPoint_injective := D.vertexPoint_injective
    curve := a
    curve_start := ha0
    curve_finish := ha1
    no_unrelated_vertex := by
      intro e v hv₁ hv₂ t ht he
      have hmem : D.vertexPoint v ∈ (a e).closedTrace :=
        ⟨t,interiorParam_mem ht,he⟩
      exact T.allowedRegion_vertex d hd hclear e v hv₁ hv₂ (hsub e hmem) }
  refine ⟨D',rfl,hpoly,?_⟩
  intro e f hc
  by_contra hn
  obtain ⟨hne,s,t,hs,ht,he⟩ := hc
  have hm₁ : (a e).toFun s ∈ T.allowedRegion d e :=
    hsub e ⟨s,interiorParam_mem hs,rfl⟩
  have hm₂ : (a e).toFun s ∈ T.allowedRegion d f :=
    hsub f ⟨t,interiorParam_mem ht,he.symm⟩
  obtain ⟨v,hv⟩ := T.allowedRegion_meet_only_vertices d hd hclear e f hne hn hm₁ hm₂
  exact D'.interior_curve_ne_vertex e v s hs hv


end PSS.Topology
