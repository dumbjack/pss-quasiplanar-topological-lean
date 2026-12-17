module

public import PSS.Topology.MeshSweepVisibility

@[expose] public section

noncomputable section
namespace PSS.Topology

theorem segmentPoint_reverse_parameter (A B : Point) (s : ℝ) :
    segmentPoint A B s = segmentPoint B A (1-s) := by
  apply Prod.ext <;> simp [segmentPoint] <;> ring

theorem det_first_hit_triangle_nondegenerate {A C D X : Point}
    (h : triangleDet A C D ≠ 0) (s : ℝ) (hs : 0 < s)
    (hX : X = segmentPoint C D s) :
    triangleDet A X C ≠ 0 := by
  rw [triangleDet_swap_last A X C,hX,triangleDet_segmentPoint_affine,
    triangleDet_self_right,mul_zero,zero_add]
  exact neg_ne_zero.mpr (mul_ne_zero hs.ne' h)

theorem det_chart_expansion (A B X C Q : Point) (hd : triangleDet A X C ≠ 0) :
    triangleDet A B Q =
      (triangleChart A X C hd Q).1 * triangleDet A B X +
      (triangleChart A X C hd Q).2 * triangleDet A B C := by
  rw [triangleChart_det_origin A X C B Q hd,triangleChart_det_origin A X C B X hd,
    triangleChart_det_origin A X C B C hd,triangleChart_B,triangleChart_C]
  ring

theorem det_positive_in_sweep_triangle {A B X C Q : Point}
    (hd : triangleDet A X C ≠ 0)
    (hX : 0 < triangleDet A B X) (hC : 0 < triangleDet A B C)
    (hQ : Q ∈ closedTriangle A X C hd) (hne : Q ≠ A) :
    0 < triangleDet A B Q := by
  let φ := triangleChart A X C hd
  have hx : 0 ≤ (φ Q).1 := hQ.1
  have hy : 0 ≤ (φ Q).2 := hQ.2.1
  have hnonzero : (φ Q).1 ≠ 0 ∨ (φ Q).2 ≠ 0 := by
    by_contra! hn
    apply hne
    apply φ.injective
    rw [show φ A = (0,0) from triangleChart_A _ _ _ _]
    exact Prod.ext hn.1 hn.2
  rw [det_chart_expansion A B X C Q hd]
  rcases hnonzero with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hx h.symm) hX) (mul_nonneg hy hC.le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hx hX.le) (mul_pos (lt_of_le_of_ne hy h.symm) hC)

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)

/-- A noncorner first ray hit on a selected edge supplies an oriented
blocker with a positive-side endpoint and a nondegenerate sweep triangle. -/
theorem first_hit_oriented_blocker (M : Set (Set Point))
    (hsub : M ⊆ T.candidateSegments)
    (i j : Corner (V := V)) (X : Point)
    (hpos : 0 < triangleDet (T.corner i) (T.corner j) X)
    (hX : X ∈ meshCuts M) (hXnot : X ∉ Set.range T.corner)
    (hn : ¬ ∃ l : Corner (V := V), closedSegment (T.corner i) (T.corner l) ∈ M ∧
      0 < triangleDet (T.corner i) (T.corner j) (T.corner l)) :
    ∃ c d : Corner (V := V), c ≠ d ∧
      0 < triangleDet (T.corner i) (T.corner j) (T.corner c) ∧
      triangleDet (T.corner i) X (T.corner c) ≠ 0 ∧
      closedSegment (T.corner c) (T.corner d) ∈ M ∧
      ∃ s ∈ Set.Ioo (0:ℝ) 1, X = segmentPoint (T.corner c) (T.corner d) s := by
  obtain ⟨L,hL⟩ := Set.mem_iUnion.mp hX
  obtain ⟨⟨u,v,huv,he⟩,_⟩ := hsub L.property
  rw [he] at hL
  obtain ⟨s,hs,hsX⟩ := hL
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 (by
    intro hh
    rw [← hh,segmentPoint_zero] at hsX
    exact hXnot ⟨u,hsX⟩)
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 (by
    intro hh
    rw [hh,segmentPoint_one] at hsX
    exact hXnot ⟨v,hsX⟩)
  have hside : 0 < triangleDet (T.corner i) (T.corner j) (T.corner u) ∨
      0 < triangleDet (T.corner i) (T.corner j) (T.corner v) := by
    by_contra! h
    rw [← hsX,triangleDet_segmentPoint_affine] at hpos
    exact (not_lt_of_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) h.1)
      (mul_nonpos_of_nonneg_of_nonpos hs.1 h.2))) hpos
  have hE : closedSegment (T.corner u) (T.corner v) ∈ M := he ▸ L.property
  rcases hside with hu | hv
  · have hiu : i ≠ u := by
      intro hh
      rw [← hh,triangleDet_self_left] at hu
      exact (lt_irrefl _) hu
    have hiv : i ≠ v := by
      intro hh
      apply hn
      refine ⟨u,?_,hu⟩
      rw [hh,closedSegment_symm]
      exact hE
    exact ⟨u,v,huv,hu,det_first_hit_triangle_nondegenerate
      (T.triples_generic i u v hiu huv hiv) s hs0 hsX.symm,hE,s,⟨hs0,hs1⟩,hsX.symm⟩
  · have hiv : i ≠ v := by
      intro hh
      rw [← hh,triangleDet_self_left] at hv
      exact (lt_irrefl _) hv
    have hiu : i ≠ u := by
      intro hh
      apply hn
      exact ⟨v,hh.symm ▸ hE,hv⟩
    have hs' : X = segmentPoint (T.corner v) (T.corner u) (1-s) :=
      hsX.symm.trans (segmentPoint_reverse_parameter _ _ _)
    exact ⟨v,u,huv.symm,hv,det_first_hit_triangle_nondegenerate
      (T.triples_generic i v u hiv huv.symm hiu) (1-s) (sub_pos.mpr hs1) hs',
      by rwa [closedSegment_symm],1-s,⟨sub_pos.mpr hs1,by linarith⟩,hs'⟩

/-- Every side of an oriented mesh chord containing a corner has a
selected neighbor on that side at the initial endpoint. The first-hit
sweep removes the previous neighbor-existence hypothesis. -/
theorem exists_positive_neighbor_of_positive_corner (M : Set (Set Point))
    (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hsat : ∀ i j : Corner (V := V), i ≠ j →
      (∀ s ∈ M, closedSegment (T.corner i) (T.corner j) ≠ s →
        T.sideCompatibility (closedSegment (T.corner i) (T.corner j)) s) →
      closedSegment (T.corner i) (T.corner j) ∈ M)
    (i j k : Corner (V := V))
    (hk : 0 < triangleDet (T.corner i) (T.corner j) (T.corner k)) :
    ∃ l : Corner (V := V), closedSegment (T.corner i) (T.corner l) ∈ M ∧
      0 < triangleDet (T.corner i) (T.corner j) (T.corner l) := by
  by_contra hn
  obtain ⟨t,ht,htM,hclear⟩ := T.exists_first_mesh_hit_without_neighbor M hB hM hsub i j k hk hn
  let X := segmentPoint (T.corner i) (T.corner k) t
  have hpos : 0 < triangleDet (T.corner i) (T.corner j) X := det_pos_on_ray hk ht.1
  have hXnot : X ∉ Set.range T.corner := by
    rintro ⟨l,hl⟩
    exact hn ⟨l,T.first_hit_corner_visible M hsat i j k l hk ht.1 hl hclear⟩
  obtain ⟨c,d,hcd,hc,hd,hE,s,hs,hX⟩ := T.first_hit_oriented_blocker M hsub i j X hpos htM hXnot hn
  obtain ⟨q,hqi,hq,hqM⟩ := T.visible_corner_in_first_hit_triangle M hB hsub hcompat hsat i c d hcd X hd
    s hs hX hXnot hE (fun z hz hA hX =>
      point_not_in_open_ray_of_no_hit ht.1 hclear hz hA hX)
  exact hn ⟨q,hqM,det_positive_in_sweep_triangle hd hpos hc hq
    (fun he => hqi (T.corner_injective he))⟩

/-- Each selected directed side with any mesh corner strictly to its
left has exactly one empty selected triangle on the left. -/
theorem exists_unique_left_triangle (M : Set (Set Point))
    (hB : T.boundarySegments ⊆ M) (hM : M.Finite)
    (hsub : M ⊆ T.candidateSegments) (hcompat : M.Pairwise T.sideCompatibility)
    (hmax : ∀ s ∈ T.candidateSegments, s ∉ M →
      ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner)
    (i j : Corner (V := V)) (hij : i ≠ j)
    (hAB : closedSegment (T.corner i) (T.corner j) ∈ M)
    (hex : ∃ k : Corner (V := V), 0 < triangleDet (T.corner i) (T.corner j) (T.corner k)) :
    ∃! k : Corner (V := V),
      0 < triangleDet (T.corner i) (T.corner j) (T.corner k) ∧
      closedSegment (T.corner i) (T.corner k) ∈ M ∧
      closedSegment (T.corner j) (T.corner k) ∈ M ∧
      ∀ s ∈ M, Disjoint s (openTriangle (T.corner i) (T.corner j) (T.corner k)) := by
  have hsat := T.maximal_mesh_global_saturation M hB hmax
  obtain ⟨k,hk⟩ := hex
  obtain ⟨q,hiq,hjq,hpos,hAC,hBC,hno⟩ := T.exists_left_triangle_of_neighbor M hsub hcompat hsat i j hij hAB
    (T.exists_positive_neighbor_of_positive_corner M hB hM hsub hcompat hsat i j k hk)
  refine ⟨q,⟨hpos,hAC,hBC,hno⟩,?_⟩
  intro r hr
  have hir : i ≠ r := by
    intro he
    have hh := hr.1
    rw [← he,triangleDet_self_left] at hh
    exact (lt_irrefl _) hh
  exact T.left_empty_triangle_unique M i j r q hij hir hiq hr.1 hpos hr.2.1 hAC hr.2.2.2 hno

end GenericTriangleSystem
end PSS.Topology
