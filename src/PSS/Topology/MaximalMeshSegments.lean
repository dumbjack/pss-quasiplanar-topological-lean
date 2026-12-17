module

public import PSS.Topology.GenericSegmentGeometry

@[expose] public section
noncomputable section
namespace PSS.Topology

/-- A finite compatible family containing prescribed members can be
extended to a cardinality-maximal compatible subfamily. -/
theorem exists_maximal_compatible_family {α : Type*} (U B : Set α)
    (hU : U.Finite) (hBU : B ⊆ U) (R : α → α → Prop)
    (hR : ∀ x y, R x y → R y x) (hB : B.Pairwise R) :
    ∃ M : Set α, B ⊆ M ∧ M ⊆ U ∧ M.Pairwise R ∧
      ∀ x ∈ U, x ∉ M → ∃ y ∈ M, ¬ R x y := by
  classical
  let W := hU.toFinset.powerset.filter
    (fun s : Finset α => B ⊆ (s : Set α) ∧ (s : Set α).Pairwise R)
  have hfiniteB := hU.subset hBU
  have hBW : hfiniteB.toFinset ∈ W := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_,?_⟩
    · intro x hx
      exact hU.mem_toFinset.mpr (hBU (hfiniteB.mem_toFinset.mp hx))
    · simpa only [Set.Finite.coe_toFinset] using And.intro (Set.Subset.rfl : B ⊆ B) hB
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image W Finset.card ⟨_,hBW⟩
  obtain ⟨hsU,hsB,hsR⟩ := Finset.mem_filter.mp hs
  have hsU' : (s : Set α) ⊆ U := by
    intro x hx
    exact hU.mem_toFinset.mp (Finset.mem_powerset.mp hsU hx)
  refine ⟨s,hsB,hsU',hsR,?_⟩
  intro x hxU hxM
  by_contra! hh
  have hxR : (↑(insert x s) : Set α).Pairwise R := by
    rw [Finset.coe_insert]
    exact hsR.insert (fun y hy _ => ⟨hh y hy,hR _ _ (hh y hy)⟩)
  have hm : insert x s ∈ W := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_,?_,hxR⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with h | h
      · subst y; exact hU.mem_toFinset.mpr hxU
      · exact Finset.mem_powerset.mp hsU h
    · intro y hy
      exact Finset.mem_insert_of_mem (hsB hy)
  have hh' := hmax (insert x s) hm
  rw [Finset.card_insert_of_notMem hxM] at hh'
  omega

theorem closedTriangle_convex (A B C : Point) (hd : triangleDet A B C ≠ 0) :
    Convex ℝ (closedTriangle A B C hd) := by
  rw [convex_iff_segment_subset]
  intro x hx y hy z hz
  rw [← closedSegment_eq_segment] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  change 0 ≤ (triangleChart A B C hd (segmentPoint x y t)).1 ∧
    0 ≤ (triangleChart A B C hd (segmentPoint x y t)).2 ∧
    (triangleChart A B C hd (segmentPoint x y t)).1 +
    (triangleChart A B C hd (segmentPoint x y t)).2 ≤ 1
  rw [triangleChart_segmentPoint]
  let u := triangleChart A B C hd x
  let v := triangleChart A B C hd y
  obtain ⟨h1,h2,h3⟩ := hx
  obtain ⟨h4,h5,h6⟩ := hy
  change 0 ≤ u.1 at h1
  change 0 ≤ u.2 at h2
  change u.1+u.2 ≤ 1 at h3
  change 0 ≤ v.1 at h4
  change 0 ≤ v.2 at h5
  change v.1+v.2 ≤ 1 at h6
  change 0 ≤ (1-t)*u.1+t*v.1 ∧ 0 ≤ (1-t)*u.2+t*v.2 ∧
    (1-t)*u.1+t*v.1+((1-t)*u.2+t*v.2) ≤ 1
  have hpos := sub_nonneg.mpr ht.2
  refine ⟨add_nonneg (mul_nonneg hpos h1) (mul_nonneg ht.1 h4),
    add_nonneg (mul_nonneg hpos h2) (mul_nonneg ht.1 h5),?_⟩
  have ha := mul_le_mul_of_nonneg_left h3 hpos
  have hb := mul_le_mul_of_nonneg_left h6 ht.1
  nlinarith

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
variable {D : Drawing G} {C : ∀ e, (D.curve e).SimpleChain} {F : Set Point}
namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)

def triangleClosed (i : Option V) : Set Point :=
  closedTriangle (T.A i) (T.B i) (T.H i) (T.positive i).ne'
def triangleOpen (i : Option V) : Set Point :=
  openTriangle (T.A i) (T.B i) (T.H i)
def boundarySide (i : Option V × Fin 3) : Set Point :=
  closedSegment (T.corner i) (T.corner (i.1,i.2+1))
def meshRegion : Set Point :=
  T.triangleClosed none \ ⋃ v : V, T.triangleOpen (some v)

theorem boundarySide_subset_triangleBoundary (i : Option V × Fin 3) :
    T.boundarySide i ⊆ triangleBoundary (T.A i.1) (T.B i.1) (T.H i.1) := by
  rcases i with ⟨i,k⟩
  fin_cases k <;> intro z hz
  · exact Or.inl (Or.inl hz)
  · exact Or.inl (Or.inr hz)
  · exact Or.inr hz

theorem boundarySide_subset_closed (i : Option V × Fin 3) :
    T.boundarySide i ⊆ T.triangleClosed i.1 :=
  (T.boundarySide_subset_triangleBoundary i).trans
    (triangleBoundary_subset_closedTriangle _ _ _ (T.positive i.1).ne')

theorem boundarySide_disjoint_own_open (i : Option V × Fin 3) :
    Disjoint (T.boundarySide i) (T.triangleOpen i.1) := by
  apply Set.disjoint_left.mpr
  intro z hz ho
  have h := T.boundarySide_subset_triangleBoundary i hz
  change z ∈ closedSegment (T.A i.1) (T.B i.1) ∪
    closedSegment (T.B i.1) (T.H i.1) ∪ closedSegment (T.H i.1) (T.A i.1) at h
  have he : z ∈ closedTriangle (T.A i.1) (T.B i.1) (T.H i.1) (T.positive i.1).ne' \ openTriangle (T.A i.1) (T.B i.1) (T.H i.1) :=
    (closedTriangle_diff_openTriangle (T.A i.1) (T.B i.1) (T.H i.1) (T.positive i.1).ne').symm ▸ h
  exact he.2 ho

theorem inner_closed_disjoint (v w : V) (hne : v ≠ w) :
    Disjoint (T.triangleClosed (some v)) (T.triangleClosed (some w)) :=
  (T.rays.disjoint v w hne).mono (T.inner_subset v) (T.inner_subset w)

theorem boundarySide_disjoint_different_triangles (i j : Option V × Fin 3)
    (hne : i.1 ≠ j.1) : Disjoint (T.boundarySide i) (T.boundarySide j) := by
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  cases i with
  | none =>
    cases j with
    | none => exact False.elim (hne rfl)
    | some w =>
      apply (T.boundarySide_disjoint_own_open (none,k)).mono_right
      exact (T.boundarySide_subset_closed (some w,l)).trans (T.outer_contains_closed_inner w)
  | some v =>
    cases j with
    | none =>
      apply (T.boundarySide_disjoint_own_open (none,l)).symm.mono_left
      exact (T.boundarySide_subset_closed (some v,k)).trans (T.outer_contains_closed_inner v)
    | some w =>
      exact (T.inner_closed_disjoint v w (fun he => hne (congrArg some he))).mono
        (T.boundarySide_subset_closed (some v,k)) (T.boundarySide_subset_closed (some w,l))

theorem boundarySide_subset_meshRegion (i : Option V × Fin 3) :
    T.boundarySide i ⊆ T.meshRegion := by
  intro z hz
  constructor
  · rcases i with ⟨i,k⟩
    cases i with
    | none => exact T.boundarySide_subset_closed (none,k) hz
    | some v =>
      exact openTriangle_subset_closedTriangle _ _ _ (T.positive none).ne'
        (T.outer_contains_closed_inner v (T.boundarySide_subset_closed (some v,k) hz))
  · intro hm
    obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hm
    rcases i with ⟨i,k⟩
    cases i with
    | none =>
      exact (Set.disjoint_left.mp (T.boundarySide_disjoint_own_open (none,k))) hz
        (T.outer_contains_closed_inner v (openTriangle_subset_closedTriangle _ _ _ (T.positive (some v)).ne' hv))
    | some w =>
      by_cases he : w = v
      · subst w
        exact (Set.disjoint_left.mp (T.boundarySide_disjoint_own_open (some v,k))) hz hv
      · exact (Set.disjoint_left.mp (T.inner_closed_disjoint w v he))
          (T.boundarySide_subset_closed (some w,k) hz)
          (openTriangle_subset_closedTriangle _ _ _ (T.positive (some v)).ne' hv)

end GenericTriangleSystem

namespace GenericTriangleSystem
variable (T : GenericTriangleSystem D C F)

def sideCompatibility (s t : Set Point) : Prop :=
  s ∩ t ⊆ Set.range T.corner

theorem sideCompatibility_symm (s t : Set Point) (h : T.sideCompatibility s t) :
    T.sideCompatibility t s := fun z hz => h ⟨hz.2,hz.1⟩

theorem boundarySide_same_triangle_compatible (i : Option V) (k l : Fin 3) (hne : k ≠ l) :
    T.sideCompatibility (T.boundarySide (i,k)) (T.boundarySide (i,l)) := by
  let a := T.corner (i,0)
  let b := T.corner (i,1)
  let c := T.corner (i,2)
  have hABC : triangleDet a b c ≠ 0 := (T.positive i).ne'
  have hABBC {z : Point} (hz1 : z ∈ closedSegment a b) (hz2 : z ∈ closedSegment b c) :
      z ∈ Set.range T.corner := by
    have h : triangleDet b a c ≠ 0 := by
      rw [triangleDet_swap]
      exact neg_ne_zero.mpr hABC
    rw [closedSegment_symm a b] at hz1
    exact ⟨(i,1), (shared_endpoint_segment_meet h hz1 hz2).symm⟩
  have hBCCA {z : Point} (hz1 : z ∈ closedSegment b c) (hz2 : z ∈ closedSegment c a) :
      z ∈ Set.range T.corner := by
    have h : triangleDet c b a ≠ 0 := by
      rw [triangleDet_reverse]
      exact neg_ne_zero.mpr hABC
    rw [closedSegment_symm b c] at hz1
    exact ⟨(i,2), (shared_endpoint_segment_meet h hz1 hz2).symm⟩
  have hCAAB {z : Point} (hz1 : z ∈ closedSegment c a) (hz2 : z ∈ closedSegment a b) :
      z ∈ Set.range T.corner := by
    have h : triangleDet a c b ≠ 0 := by
      rw [triangleDet_swap_last]
      exact neg_ne_zero.mpr hABC
    rw [closedSegment_symm c a] at hz1
    exact ⟨(i,0), (shared_endpoint_segment_meet h hz1 hz2).symm⟩
  fin_cases k <;> fin_cases l <;> try contradiction
  all_goals
    intro z hz
    first
    | exact hABBC hz.1 hz.2
    | exact hABBC hz.2 hz.1
    | exact hBCCA hz.1 hz.2
    | exact hBCCA hz.2 hz.1
    | exact hCAAB hz.1 hz.2
    | exact hCAAB hz.2 hz.1

def boundarySegments : Set (Set Point) := Set.range T.boundarySide

def candidateSegments : Set (Set Point) :=
  {s | (∃ i j : Option V × Fin 3, i ≠ j ∧ s = closedSegment (T.corner i) (T.corner j)) ∧
    s ⊆ T.meshRegion}

theorem candidateSegments_finite : T.candidateSegments.Finite := by
  classical
  let S := Set.range (fun p : (Option V × Fin 3) × (Option V × Fin 3) =>
    closedSegment (T.corner p.1) (T.corner p.2))
  apply (Set.finite_range (fun p : (Option V × Fin 3) × (Option V × Fin 3) =>
    closedSegment (T.corner p.1) (T.corner p.2))).subset
  rintro s ⟨⟨i,j,hne,rfl⟩,hs⟩
  exact ⟨(i,j),rfl⟩

theorem boundarySegments_subset_candidateSegments :
    T.boundarySegments ⊆ T.candidateSegments := by
  rintro s ⟨⟨i,k⟩,rfl⟩
  have hne : (i,k) ≠ (i,k+1) := by
    intro he
    have h := congrArg Prod.snd he
    fin_cases k <;> norm_num at h
  exact ⟨⟨(i,k),(i,k+1),hne,rfl⟩,T.boundarySide_subset_meshRegion (i,k)⟩

theorem boundarySegments_compatible : T.boundarySegments.Pairwise T.sideCompatibility := by
  rintro s ⟨⟨i,k⟩,rfl⟩ t ⟨⟨j,l⟩,rfl⟩ hne
  by_cases he : i=j
  · subst j
    exact T.boundarySide_same_triangle_compatible i k l
      (fun h => hne (congrArg T.boundarySide (congrArg (fun x => (i,x)) h)))
  · intro z hz
    exact False.elim ((Set.disjoint_left.mp
      (T.boundarySide_disjoint_different_triangles (i,k) (j,l) he)) hz.1 hz.2)

/-- A genuine finite maximal noncrossing segment system in the
triangle-with-holes region. Every boundary side is included, and an
additional admissible segment not already selected necessarily meets
a selected segment away from all mesh corners. Coverage by triangular
faces is not asserted here. -/
theorem exists_maximal_mesh_segments :
    ∃ M : Set (Set Point), T.boundarySegments ⊆ M ∧ M ⊆ T.candidateSegments ∧
      M.Finite ∧ M.Pairwise T.sideCompatibility ∧
      ∀ s ∈ T.candidateSegments, s ∉ M →
        ∃ t ∈ M, ∃ z, z ∈ s ∧ z ∈ t ∧ z ∉ Set.range T.corner := by
  obtain ⟨M,hB,hU,hM,hmax⟩ := exists_maximal_compatible_family
    T.candidateSegments T.boundarySegments T.candidateSegments_finite
    T.boundarySegments_subset_candidateSegments T.sideCompatibility
    T.sideCompatibility_symm T.boundarySegments_compatible
  refine ⟨M,hB,hU,T.candidateSegments_finite.subset hU,hM,?_⟩
  intro s hs hnot
  obtain ⟨t,ht,hbad⟩ := hmax s hs hnot
  have hbad' : ¬ (s ∩ t ⊆ Set.range T.corner) := hbad
  obtain ⟨z,hz,hzn⟩ := Set.not_subset.mp hbad'
  exact ⟨t,ht,z,hz.1,hz.2,hzn⟩

end GenericTriangleSystem
end PSS.Topology
