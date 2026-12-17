module

public import PSS.Topology.PolygonalClearance

@[expose] public section
open unitInterval
noncomputable section
namespace PSS.Topology

theorem segmentPoint_zero (x y : Point) : segmentPoint x y 0 = x := by
  simp [segmentPoint]
theorem segmentPoint_one (x y : Point) : segmentPoint x y 1 = y := by
  simp [segmentPoint]

theorem closedSegment_left (x y : Point) : x ∈ closedSegment x y :=
  ⟨0,by norm_num,segmentPoint_zero x y⟩
theorem closedSegment_right (x y : Point) : y ∈ closedSegment x y :=
  ⟨1,by norm_num,segmentPoint_one x y⟩

theorem closedSegment_subsegment {a b x y : Point}
    (hx : x ∈ closedSegment a b) (hy : y ∈ closedSegment a b) :
    closedSegment x y ⊆ closedSegment a b := by
  simp only [closedSegment_eq_segment] at hx hy ⊢
  exact (convex_segment a b).segment_subset hx hy

/-- Two incident segments overlapping away from their common endpoint
can be replaced by a single segment in their union. -/
theorem closedSegment_shortcut_of_overlap {x y z p : Point}
    (hp₁ : p ∈ closedSegment x y) (hp₂ : p ∈ closedSegment y z) (hp : p ≠ y) :
    closedSegment x z ⊆ closedSegment x y ∪ closedSegment y z := by
  obtain ⟨s,hs,hsP⟩ := hp₁
  obtain ⟨t,ht,htP⟩ := hp₂
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 (by
    intro h; subst s; exact hp ((segmentPoint_one x y).symm.trans hsP).symm)
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by
    intro h; rw [← h,segmentPoint_zero] at htP; exact hp htP.symm)
  have hcoord1 : (1-s)*(x.1-y.1) = t*(z.1-y.1) := by
    have h := congrArg Prod.fst (hsP.trans htP.symm)
    change (1-s)*x.1+s*y.1 = (1-t)*y.1+t*z.1 at h
    nlinarith
  have hcoord2 : (1-s)*(x.2-y.2) = t*(z.2-y.2) := by
    have h := congrArg Prod.snd (hsP.trans htP.symm)
    change (1-s)*x.2+s*y.2 = (1-t)*y.2+t*z.2 at h
    nlinarith
  by_cases htS : t ≤ 1-s
  · let q := t/(1-s)
    have hq : q ∈ Set.Icc (0:ℝ) 1 :=
      ⟨div_nonneg ht0.le (sub_nonneg.mpr hs1.le),(div_le_iff₀ (sub_pos.mpr hs1)).mpr (by simpa using htS)⟩
    have hx : x ∈ closedSegment y z := by
      refine ⟨q,hq,?_⟩
      apply Prod.ext <;> dsimp [segmentPoint,q] <;> field_simp [ne_of_gt (sub_pos.mpr hs1)] <;> nlinarith
    exact fun w hw => Or.inr (closedSegment_subsegment hx (closedSegment_right y z) hw)
  · have hts : 1-s < t := lt_of_not_ge htS
    let q := 1-(1-s)/t
    have hq : q ∈ Set.Icc (0:ℝ) 1 := by
      constructor
      · dsimp [q]; exact sub_nonneg.mpr ((div_le_iff₀ ht0).mpr (by linarith))
      · dsimp [q]; linarith [div_nonneg (sub_nonneg.mpr hs1.le) ht0.le]
    have hz : z ∈ closedSegment x y := by
      refine ⟨q,hq,?_⟩
      apply Prod.ext <;> dsimp [segmentPoint,q] <;> field_simp [ht0.ne'] <;> nlinarith
    exact fun w hw => Or.inl (closedSegment_subsegment (closedSegment_left x y) hz hw)

theorem PolygonalIn.start_mem {S : Set Point} {x y : Point} {n : ℕ}
    (h : PolygonalIn S x y n) : x ∈ S := by
  induction h with
  | refl hx => exact hx
  | step _ _ ih => exact ih

theorem PolygonalIn.to_indexed_chain {S : Set Point} {x y : Point} {n : ℕ}
    (h : PolygonalIn S x y n) :
    ∃ f : ℕ → Point, f 0 = x ∧ f n = y ∧
      ∀ j < n, closedSegment (f j) (f (j+1)) ⊆ S := by
  induction h with
  | refl hx =>
    exact ⟨fun _ => _,rfl,rfl,by intro j hj; omega⟩
  | @step y z n h hs ih =>
    obtain ⟨f,hf0,hfn,hf⟩ := ih
    let g : ℕ → Point := fun j => if j ≤ n then f j else z
    refine ⟨g,by simp [g,hf0],by simp [g],?_⟩
    intro j hj
    by_cases hj' : j < n
    · simpa [g,le_of_lt hj',Nat.succ_le_of_lt hj'] using hf j hj'
    · have hje : j = n := by omega
      subst j
      simpa [g,hfn] using hs

theorem indexed_chain_walk {S : Set Point} (f : ℕ → Point)
    (i n : ℕ) (hi : f i ∈ S)
    (h : ∀ j, i ≤ j → j < i+n → closedSegment (f j) (f (j+1)) ⊆ S) :
    PolygonalIn S (f i) (f (i+n)) n := by
  induction n with
  | zero => simpa using PolygonalIn.refl (f i) hi
  | succ n ih =>
    have hw := ih (fun j hj hj' => h j hj (by omega))
    exact PolygonalIn.step hw (h (i+n) (by omega) (by omega))

theorem PolygonalIn.trans {S : Set Point} {x y z : Point} {m n : ℕ}
    (h₁ : PolygonalIn S x y m) (h₂ : PolygonalIn S y z n) :
    PolygonalIn S x z (m+n) := by
  induction h₂ with
  | refl hx => simpa using h₁
  | step h hs ih => exact PolygonalIn.step ih hs


/-- Minimum segment count eliminates zero-length segments, intersections
between nonadjacent segments, and overlaps of adjacent segments. -/
theorem minimal_indexed_chain_geometry {S : Set Point} (f : ℕ → Point) (n : ℕ)
    (h0 : f 0 ∈ S)
    (hstep : ∀ i < n, closedSegment (f i) (f (i+1)) ⊆ S)
    (hmin : ∀ m, PolygonalIn S (f 0) (f n) m → n ≤ m) :
    (∀ i < n, f i ≠ f (i+1)) ∧
    (∀ i j, i+1 < j → j < n →
      Disjoint (closedSegment (f i) (f (i+1))) (closedSegment (f j) (f (j+1)))) ∧
    (∀ i, i+1 < n → ∀ p ∈ closedSegment (f i) (f (i+1)),
      p ∈ closedSegment (f (i+1)) (f (i+2)) → p = f (i+1)) := by
  have hmem (i : ℕ) (hi : i ≤ n) : f i ∈ S := by
    cases i with
    | zero => exact h0
    | succ j => exact hstep j (by omega) (closedSegment_right _ _)
  have hpref (i : ℕ) (hi : i ≤ n) : PolygonalIn S (f 0) (f i) i := by
    simpa using indexed_chain_walk f 0 i h0 (fun j _ hj => hstep j (by omega))
  have hsuf (i : ℕ) (hi : i ≤ n) : PolygonalIn S (f i) (f n) (n-i) := by
    have hw := indexed_chain_walk f i (n-i) (hmem i hi)
      (fun j _ hj => hstep j (by omega))
    simpa only [Nat.add_sub_of_le hi] using hw
  refine ⟨?_,?_,?_⟩
  · intro i hi he
    have hA := hpref i hi.le
    have hB := hsuf (i+1) (by omega)
    rw [← he] at hB
    have hle := hmin _ (hA.trans hB)
    omega
  · intro i j hij hj
    apply Set.disjoint_left.mpr
    intro p hp hq
    have hA := hpref i (by omega)
    have hB := hsuf (j+1) (by omega)
    have hi : i < n := by omega
    have hs₁ : closedSegment (f i) p ⊆ S :=
      (closedSegment_subsegment (closedSegment_left _ _) hp).trans (hstep i hi)
    have hs₂ : closedSegment p (f (j+1)) ⊆ S :=
      (closedSegment_subsegment hq (closedSegment_right _ _)).trans (hstep j hj)
    have hle := hmin _ ((PolygonalIn.step (PolygonalIn.step hA hs₁) hs₂).trans hB)
    omega
  · intro i hi p hp hq
    by_contra hne
    have hA := hpref i (by omega)
    have hB := hsuf (i+2) (by omega)
    have hseg : closedSegment (f i) (f (i+2)) ⊆ S := by
      intro z hz
      rcases closedSegment_shortcut_of_overlap hp hq hne hz with h | h
      · exact hstep i (by omega) h
      · exact hstep (i+1) hi h
    have hle := hmin _ ((PolygonalIn.step hA hseg).trans hB)
    omega

theorem exists_minimal_indexed_chain {S : Set Point} {x y : Point}
    (hex : ∃ n, PolygonalIn S x y n) :
    ∃ (n : ℕ) (f : ℕ → Point), f 0 = x ∧ f n = y ∧
      (∀ i < n, closedSegment (f i) (f (i+1)) ⊆ S) ∧
      (∀ i < n, f i ≠ f (i+1)) ∧
      (∀ i j, i+1 < j → j < n →
        Disjoint (closedSegment (f i) (f (i+1))) (closedSegment (f j) (f (j+1)))) ∧
      (∀ i, i+1 < n → ∀ p ∈ closedSegment (f i) (f (i+1)),
        p ∈ closedSegment (f (i+1)) (f (i+2)) → p = f (i+1)) := by
  classical
  let n := Nat.find hex
  have hn : PolygonalIn S x y n := Nat.find_spec hex
  obtain ⟨f,hf0,hfn,hstep⟩ := hn.to_indexed_chain
  have hmin (m : ℕ) (hm : PolygonalIn S (f 0) (f n) m) : n ≤ m := by
    rw [hf0,hfn] at hm
    exact Nat.find_min' hex hm
  have h0 : f 0 ∈ S := hf0.symm ▸ hn.start_mem
  exact ⟨n,f,hf0,hfn,hstep,minimal_indexed_chain_geometry f n h0 hstep hmin⟩


theorem segmentPath_injective {x y : Point} (hne : x ≠ y) :
    Function.Injective (segmentPath x y) := by
  intro s t he
  apply Subtype.ext
  by_contra hn
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  change (1-(s:ℝ))*x.1+(s:ℝ)*y.1 =
    (1-(t:ℝ))*x.1+(t:ℝ)*y.1 at h1
  change (1-(s:ℝ))*x.2+(s:ℝ)*y.2 =
    (1-(t:ℝ))*x.2+(t:ℝ)*y.2 at h2
  have h1' : ((s:ℝ)-(t:ℝ))*(y.1-x.1) = 0 := by linarith
  have h2' : ((s:ℝ)-(t:ℝ))*(y.2-x.2) = 0 := by linarith
  have hst : (s:ℝ)-(t:ℝ) ≠ 0 := sub_ne_zero.mpr hn
  exact hne (Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left hst)).symm
    (sub_eq_zero.mp ((mul_eq_zero.mp h2').resolve_left hst)).symm)

/-- Concatenation of two simple paths meeting only at their common
endpoint is again simple. -/
theorem Path.trans_injective_of_only_seam {x y z : Point}
    (a : Path x y) (b : Path y z)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hsep : ∀ p ∈ Set.range a, p ∈ Set.range b → p = y) :
    Function.Injective (a.trans b) := by
  intro s t he
  rw [Path.trans_apply,Path.trans_apply] at he
  split_ifs at he with hs ht ht
  · have h := congrArg Subtype.val (ha he)
    apply Subtype.ext
    change 2*(s:ℝ) = 2*(t:ℝ) at h
    linarith
  · have hm := hsep _ ⟨_,rfl⟩ ⟨_,he.symm⟩
    have hq := hb (he.symm.trans (hm.trans b.source.symm))
    have h := congrArg Subtype.val hq
    change 2*(t:ℝ)-1 = 0 at h
    exfalso
    exact ht (by linarith)
  · have hm := hsep _ ⟨_,rfl⟩ ⟨_,he⟩
    have hq := hb (he.trans (hm.trans b.source.symm))
    have h := congrArg Subtype.val hq
    change 2*(s:ℝ)-1 = 0 at h
    exfalso
    exact hs (by linarith)
  · have h := congrArg Subtype.val (hb he)
    apply Subtype.ext
    change 2*(s:ℝ)-1 = 2*(t:ℝ)-1 at h
    linarith

def indexedChainTrace (f : ℕ → Point) (n : ℕ) : Set Point :=
  {p | ∃ i < n, p ∈ closedSegment (f i) (f (i+1))}

theorem indexedChainTrace_succ (f : ℕ → Point) (n : ℕ) :
    indexedChainTrace f (n+1) =
      indexedChainTrace f n ∪ closedSegment (f n) (f (n+1)) := by
  ext p
  constructor
  · rintro ⟨i,hi,hp⟩
    by_cases h : i < n
    · exact Or.inl ⟨i,h,hp⟩
    · have he : i = n := by omega
      subst i
      exact Or.inr hp
  · rintro (h | h)
    · obtain ⟨i,hi,hp⟩ := h
      exact ⟨i,by omega,hp⟩
    · exact ⟨n,by omega,h⟩

theorem indexedChainTrace_one (f : ℕ → Point) :
    indexedChainTrace f 1 = closedSegment (f 0) (f 1) := by
  ext p
  constructor
  · rintro ⟨i,hi,hp⟩
    have he : i = 0 := by omega
    subst i
    exact hp
  · intro hp
    exact ⟨0,by omega,hp⟩

/-- A chain with nondegenerate segments, no nonadjacent intersections,
and only common endpoints at adjacent intersections realizes a simple
polygonal path with exactly its prescribed geometric trace. -/
theorem indexed_chain_simple_path (f : ℕ → Point) :
    ∀ n : ℕ, 0 < n →
      (∀ i < n, f i ≠ f (i+1)) →
      (∀ i j, i+1 < j → j < n →
        Disjoint (closedSegment (f i) (f (i+1))) (closedSegment (f j) (f (j+1)))) →
      (∀ i, i+1 < n → ∀ p ∈ closedSegment (f i) (f (i+1)),
        p ∈ closedSegment (f (i+1)) (f (i+2)) → p = f (i+1)) →
      ∃ γ : Path (f 0) (f n), Function.Injective γ ∧
        Set.range γ = indexedChainTrace f n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hn hne hdis hadj
    by_cases hz : n = 0
    · subst n
      exact ⟨segmentPath _ _,segmentPath_injective (hne 0 (by omega)),
        (segmentPath_range _ _).trans (indexedChainTrace_one f).symm⟩
    have hp : 0 < n := Nat.pos_of_ne_zero hz
    obtain ⟨γ,hγ,hrange⟩ := ih hp
      (fun i hi => hne i (by omega))
      (fun i j hij hj => hdis i j hij (by omega))
      (fun i hi p h₁ h₂ => hadj i (by omega) p h₁ h₂)
    let β := segmentPath (f n) (f (n+1))
    have hβ : Function.Injective β := segmentPath_injective (hne n (by omega))
    have hβrange : Set.range β = closedSegment (f n) (f (n+1)) := segmentPath_range _ _
    have hsep (p : Point) (hp : p ∈ Set.range γ) (hq : p ∈ Set.range β) :
        p = f n := by
      rw [hrange] at hp
      rw [hβrange] at hq
      obtain ⟨i,hi,hp⟩ := hp
      by_cases hh : i+1 < n
      · exact False.elim ((Set.disjoint_left.mp (hdis i n hh (by omega))) hp hq)
      · have he : i+1 = n := by omega
        have h' : p ∈ closedSegment (f (i+1)) (f (i+2)) := by
          have h2 : i+2 = n+1 := by omega
          rwa [he,h2]
        rw [← he]
        exact hadj i (by omega) p hp h'
    refine ⟨γ.trans β,Path.trans_injective_of_only_seam γ β hγ hβ hsep,?_⟩
    rw [Path.trans_range,hrange,hβrange,indexedChainTrace_succ]

/-- Every finite polygonal walk between distinct points can be replaced
by a simple polygonal path entirely in the same allowed region. -/
theorem exists_simple_polygonal_path {S : Set Point} {x y : Point}
    (hne : x ≠ y) (hex : ∃ n, PolygonalIn S x y n) :
    ∃ (n : ℕ) (f : ℕ → Point) (γ : Path x y),
      0 < n ∧ f 0 = x ∧ f n = y ∧ Function.Injective γ ∧
      Set.range γ = indexedChainTrace f n ∧ Set.range γ ⊆ S := by
  obtain ⟨n,f,hf0,hfn,hs,hne',hd,ha⟩ := exists_minimal_indexed_chain hex
  have hn : 0 < n := by
    by_contra! hn
    have he : n = 0 := by omega
    subst n
    exact hne (hf0.symm.trans hfn)
  obtain ⟨γ,hγ,hrange⟩ := indexed_chain_simple_path f n hn hne' hd ha
  let g : Path x y := γ.cast hf0.symm hfn.symm
  have hg : Function.Injective g := by
    dsimp only [g]; rw [Path.cast_coe]; exact hγ
  have hgrange : Set.range g = indexedChainTrace f n := by
    dsimp only [g]; rw [Path.cast_coe]; exact hrange
  refine ⟨n,f,g,hn,hf0,hfn,hg,hgrange,?_⟩
  rw [hgrange]
  rintro p ⟨i,hi,hp⟩
  exact hs i hi hp

end PSS.Topology
