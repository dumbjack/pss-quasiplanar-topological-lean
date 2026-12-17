module

public import PSS.Topology.HalfplaneCrosscut
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section
open unitInterval
noncomputable section
namespace PSS.Topology

def upperClosed : Set Point := {p | 0 ≤ p.2}

def upperOpen : Set Point := {p | 0 < p.2}

theorem upperClosed_convex : Convex ℝ upperClosed :=
  convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ).isLinear 0

theorem upperClosed_closed : IsClosed upperClosed :=
  isClosed_le continuous_const continuous_snd

theorem upperOpen_open : IsOpen upperOpen :=
  isOpen_lt continuous_const continuous_snd

theorem point_paths_alternate {l q r z : ℝ} (hlq : l < q) (hqr : q < r) (hrz : r < z)
    (a : Path (l,(0 : ℝ)) (r,(0 : ℝ))) (b : Path (q,(0 : ℝ)) (z,(0 : ℝ)))
    (ha : ∀ t : I, a t ∈ upperClosed) (hb : ∀ t : I, b t ∈ upperClosed) :
    ∃ s t : I, a s = b t := by
  let φ : Point → ℂ := fun p => (p.1:ℂ)+(p.2:ℂ)*Complex.I
  have hφ : Continuous φ := by fun_prop
  have hφinj : Function.Injective φ := by
    intro x y he
    apply Prod.ext
    · have h := congrArg Complex.re he
      simpa [φ,Complex.mul_re] using h
    · have h := congrArg Complex.im he
      simpa [φ,Complex.mul_im] using h
  let A : C(I,ℂ) := ⟨φ ∘ a,hφ.comp a.continuous⟩
  let B : C(I,ℂ) := ⟨φ ∘ b,hφ.comp b.continuous⟩
  obtain ⟨s,t,he⟩ := halfplane_alternating_paths_meet A B l q r z hlq hqr hrz
    (by change φ (a 0) = _; rw [a.source]; simp [φ])
    (by change φ (a 1) = _; rw [a.target]; simp [φ])
    (by change φ (b 0) = _; rw [b.source]; simp [φ])
    (by change φ (b 1) = _; rw [b.target]; simp [φ])
    (by intro t; change 0 ≤ (φ (a t)).im; simpa [φ,Complex.mul_im] using (show 0 ≤ (a t).2 from ha t))
    (by intro t; change 0 ≤ (φ (b t)).im; simpa [φ,Complex.mul_im] using (show 0 ≤ (b t).2 from hb t))
  exact ⟨s,t,hφinj he⟩

/-- No path avoiding a wall in the closed upper half-plane can join
an interior base point to a real point strictly outside the base. -/
theorem wall_blocks_escape {l r q z : ℝ}
    (a : Path (l,(0 : ℝ)) (r,(0 : ℝ))) (ha : ∀ t : I, a t ∈ upperClosed)
    (hlq : l < q) (hqr : q < r) (hz : z < l ∨ r < z) :
    ¬ JoinedIn (upperClosed \ Set.range a) (q,(0 : ℝ)) (z,(0 : ℝ)) := by
  rintro ⟨b,hb⟩
  rcases hz with hz | hz
  · obtain ⟨s,t,he⟩ := point_paths_alternate hz hlq hqr b.symm a
      (by intro t; exact (hb (σ t)).1) ha
    exact (hb (σ s)).2 ⟨t,he.symm⟩
  · obtain ⟨s,t,he⟩ := point_paths_alternate hlq hqr hz a b ha (fun t => (hb t).1)
    exact (hb t).2 ⟨s,he⟩

def halfplaneLune (W : Set Point) (l r : ℝ) : Set Point :=
  {p | 0 < p.2 ∧ ∃ q : ℝ, l < q ∧ q < r ∧
      JoinedIn (upperClosed \ W) (q,(0 : ℝ)) p}

theorem halfplaneLune_subset_upper (W : Set Point) (l r : ℝ) :
    halfplaneLune W l r ⊆ upperOpen := fun _ h => h.1

theorem halfplaneLune_avoids_wall (W : Set Point) (l r : ℝ) :
    Disjoint (halfplaneLune W l r) W := by
  apply Set.disjoint_left.mpr
  rintro p ⟨_,q,_,_,hj⟩ hw
  exact hj.target_mem.2 hw

theorem joinedIn_of_convex {S : Set Point} (hc : Convex ℝ S)
    {x y : Point} (hx : x ∈ S) (hy : y ∈ S) : JoinedIn S x y :=
  (hc.isPathConnected ⟨x,hx⟩).joinedIn x hx y hy

theorem halfplaneLune_open {W : Set Point} (hW : IsClosed W) (l r : ℝ) :
    IsOpen (halfplaneLune W l r) := by
  apply Metric.isOpen_iff.mpr
  rintro p ⟨hp,q,hql,hqr,hj⟩
  obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp (upperOpen_open.inter hW.isOpen_compl) p
    ⟨hp,hj.target_mem.2⟩
  refine ⟨ε,hε,?_⟩
  intro x hx
  have hsub : Metric.ball p ε ⊆ upperClosed \ W := fun z hz =>
    ⟨show 0 ≤ z.2 from le_of_lt (show 0 < z.2 from (hs hz).1),(hs hz).2⟩
  have hh := joinedIn_of_convex (convex_ball p ε) (Metric.mem_ball_self hε) hx
  exact ⟨(hs hx).1,q,hql,hqr,hj.trans (hh.mono hsub)⟩

theorem halfplaneLune_closure_subset_upper (W : Set Point) (l r : ℝ) :
    closure (halfplaneLune W l r) ⊆ upperClosed :=
  closure_minimal (fun _ h => h.1.le) upperClosed_closed

/-- The boundary of the region constructed by reachability is contained
in the wall and its closed base. This is the specific Jordan-region
boundary fact needed in the lune argument, obtained by crosscuts. -/
theorem halfplaneLune_frontier {l r : ℝ}
    (a : Path (l,(0 : ℝ)) (r,(0 : ℝ))) (ha : ∀ t : I, a t ∈ upperClosed) (hlr : l < r) :
    frontier (halfplaneLune (Set.range a) l r) ⊆ horizontalBase l r ∪ Set.range a := by
  let W := Set.range a
  let U := halfplaneLune W l r
  have hW : IsClosed W := (isCompact_range a.continuous).isClosed
  have hU := halfplaneLune_open hW l r
  intro p hp
  change p ∈ frontier U at hp
  rw [frontier,hU.interior_eq] at hp
  have hpY : 0 ≤ p.2 := halfplaneLune_closure_subset_upper W l r hp.1
  by_cases hw : p ∈ W
  · exact Or.inr hw
  by_cases hy : 0 < p.2
  · obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp (upperOpen_open.inter hW.isOpen_compl) p ⟨hy,hw⟩
    obtain ⟨x,hx,hd⟩ := Metric.mem_closure_iff.mp hp.1 ε hε
    have hxb : x ∈ Metric.ball p ε := Metric.mem_ball.mpr (by rw [dist_comm]; exact hd)
    have hsub : Metric.ball p ε ⊆ upperClosed \ W := fun z hz =>
      ⟨show 0 ≤ z.2 from le_of_lt (show 0 < z.2 from (hs hz).1),(hs hz).2⟩
    obtain ⟨_,q,hql,hqr,hj⟩ := hx
    have hh := joinedIn_of_convex (convex_ball p ε) hxb (Metric.mem_ball_self hε)
    exact False.elim (hp.2 ⟨hy,q,hql,hqr,hj.trans (hh.mono hsub)⟩)
  have hy0 : p.2 = 0 := le_antisymm (le_of_not_gt hy) hpY
  by_cases hbase : p.1 ∈ Set.Icc l r
  · exact Or.inl ⟨by simpa [min_eq_left hlr.le,max_eq_right hlr.le] using hbase,hy0⟩
  have hout : p.1 < l ∨ r < p.1 := by
    by_contra! hn
    exact hbase ⟨hn.1,hn.2⟩
  obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp hW.isOpen_compl p hw
  obtain ⟨x,hx,hd⟩ := Metric.mem_closure_iff.mp hp.1 ε hε
  have hxb : x ∈ Metric.ball p ε := Metric.mem_ball.mpr (by rw [dist_comm]; exact hd)
  have hx' : x ∈ upperClosed := hx.1.le
  have hp' : p ∈ upperClosed := hpY
  have hsub : Metric.ball p ε ∩ upperClosed ⊆ upperClosed \ W :=
    fun z hz => ⟨hz.2,hs hz.1⟩
  have hh := joinedIn_of_convex ((convex_ball p ε).inter upperClosed_convex)
    (show x ∈ Metric.ball p ε ∩ upperClosed from ⟨hxb,hx'⟩)
    (show p ∈ Metric.ball p ε ∩ upperClosed from ⟨Metric.mem_ball_self hε,hp'⟩)
  obtain ⟨_,q,hql,hqr,hj⟩ := hx
  have hjoin := hj.trans (hh.mono hsub)
  have hpeq : p = (p.1,0) := Prod.ext rfl hy0
  rw [hpeq] at hjoin
  exact False.elim (wall_blocks_escape a ha hql hqr hout hjoin)

/-- Every point in the relative interior of the base not on the wall
has a whole upper half-neighborhood contained in the lune. -/
theorem halfplaneLune_entry {W : Set Point} (hW : IsClosed W) {l q r : ℝ}
    (hlq : l < q) (hqr : q < r) (hq : (q,(0 : ℝ)) ∉ W) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ Metric.ball (q,(0 : ℝ)) ε,
      0 < p.2 → p ∈ halfplaneLune W l r := by
  obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp hW.isOpen_compl (q,0) hq
  refine ⟨ε,hε,?_⟩
  intro p hp hy
  have hsub : Metric.ball (q,(0 : ℝ)) ε ∩ upperClosed ⊆ upperClosed \ W :=
    fun z hz => ⟨hz.2,hs hz.1⟩
  have hj := joinedIn_of_convex ((convex_ball (q,(0 : ℝ)) ε).inter upperClosed_convex)
    (show (q,(0 : ℝ)) ∈ Metric.ball (q,(0 : ℝ)) ε ∩ upperClosed from
      ⟨Metric.mem_ball_self hε,show (0:ℝ) ≤ 0 from le_rfl⟩)
    (show p ∈ Metric.ball (q,(0 : ℝ)) ε ∩ upperClosed from ⟨hp,hy.le⟩)
  exact ⟨hy,q,hlq,hqr,hj.mono hsub⟩

/-- A convex escape set disjoint from the wall and meeting the real
axis outside the base is disjoint from the lune. This will enforce
the two other triangle-side inequalities. -/
theorem halfplaneLune_avoids_convex_escape {l r z : ℝ}
    (a : Path (l,(0 : ℝ)) (r,(0 : ℝ))) (ha : ∀ t : I, a t ∈ upperClosed)
    (B : Set Point) (hB : Convex ℝ B) (hdis : Disjoint B (Set.range a))
    (hz : z < l ∨ r < z) (hzB : (z,(0 : ℝ)) ∈ B) :
    Disjoint (halfplaneLune (Set.range a) l r) B := by
  apply Set.disjoint_left.mpr
  rintro p ⟨hp,q,hql,hqr,hj⟩ hpB
  have hsub : B ∩ upperClosed ⊆ upperClosed \ Set.range a :=
    fun x hx => ⟨hx.2,(Set.disjoint_left.mp hdis) hx.1⟩
  have hh := joinedIn_of_convex (hB.inter upperClosed_convex)
    (show p ∈ B ∩ upperClosed from ⟨hpB,hp.le⟩)
    (show (z,(0 : ℝ)) ∈ B ∩ upperClosed from ⟨hzB,show (0:ℝ) ≤ 0 from le_rfl⟩)
  exact wall_blocks_escape a ha hql hqr hz (hj.trans (hh.mono hsub))


/-- Open Euclidean triangle with a horizontal lower side and arbitrary
upper vertex (c,h), h>0. The other two sides are affine inequalities. -/
def horizontalTriangle (a b c h : ℝ) : Set Point :=
  {p | 0 < p.2 ∧ h*a < h*p.1-(c-a)*p.2 ∧
    h*p.1-(c-b)*p.2 < h*b}

theorem halfplaneLune_subset_triangle {a b c h l r : ℝ}
    (hal : a < l) (hrb : r < b) (hlr : l < r) (hh : 0 < h)
    (γ : Path (l,(0:ℝ)) (r,(0:ℝ)))
    (hwall : ∀ t : I, γ t ∈ upperClosed ∧
      h*a < h*(γ t).1-(c-a)*(γ t).2 ∧
      h*(γ t).1-(c-b)*(γ t).2 < h*b) :
    halfplaneLune (Set.range γ) l r ⊆ horizontalTriangle a b c h := by
  let L : Point →ₗ[ℝ] ℝ := h • LinearMap.fst ℝ ℝ ℝ - (c-a) • LinearMap.snd ℝ ℝ ℝ
  let R : Point →ₗ[ℝ] ℝ := h • LinearMap.fst ℝ ℝ ℝ - (c-b) • LinearMap.snd ℝ ℝ ℝ
  let BL : Set Point := {p | L p ≤ h*a}
  let BR : Set Point := {p | h*b ≤ R p}
  have hL (p : Point) : L p = h*p.1-(c-a)*p.2 := rfl
  have hR (p : Point) : R p = h*p.1-(c-b)*p.2 := rfl
  have hBL : Convex ℝ BL := convex_halfSpace_le L.isLinear _
  have hBR : Convex ℝ BR := convex_halfSpace_ge R.isLinear _
  have hdL : Disjoint BL (Set.range γ) := by
    apply Set.disjoint_left.mpr
    rintro p hp ⟨t,rfl⟩
    change L (γ t) ≤ h*a at hp
    rw [hL] at hp
    exact (not_le_of_gt (hwall t).2.1) hp
  have hdR : Disjoint BR (Set.range γ) := by
    apply Set.disjoint_left.mpr
    rintro p hp ⟨t,rfl⟩
    change h*b ≤ R (γ t) at hp
    rw [hR] at hp
    exact (not_le_of_gt (hwall t).2.2) hp
  have haB : (a,(0:ℝ)) ∈ BL := by
    change L (a,(0:ℝ)) ≤ h*a
    rw [hL]; simp
  have hbB : (b,(0:ℝ)) ∈ BR := by
    change h*b ≤ R (b,(0:ℝ))
    rw [hR]; simp
  have hdUL := halfplaneLune_avoids_convex_escape γ (fun t => (hwall t).1)
    BL hBL hdL (Or.inl hal) haB
  have hdUR := halfplaneLune_avoids_convex_escape γ (fun t => (hwall t).1)
    BR hBR hdR (Or.inr hrb) hbB
  intro p hp
  refine ⟨hp.1,?_,?_⟩
  · have hn := (Set.disjoint_left.mp hdUL) hp
    change ¬ L p ≤ h*a at hn
    rw [hL] at hn
    exact lt_of_not_ge hn
  · have hn := (Set.disjoint_left.mp hdUR) hp
    change ¬ h*b ≤ R p at hn
    rw [hR] at hn
    exact lt_of_not_ge hn

/-- The wall path has no boundary contacts except its two endpoints. -/
theorem wall_real_point_eq_endpoint {l r q : ℝ}
    (γ : Path (l,(0:ℝ)) (r,(0:ℝ)))
    (hi : ∀ t : I, 0 < (t:ℝ) → (t:ℝ) < 1 → 0 < (γ t).2)
    (hq : (q,(0:ℝ)) ∈ Set.range γ) :
    q = l ∨ q = r := by
  obtain ⟨t,ht⟩ := hq
  by_cases h0 : t = 0
  · subst t
    rw [γ.source] at ht
    exact Or.inl (congrArg Prod.fst ht).symm
  by_cases h1 : t = 1
  · subst t
    rw [γ.target] at ht
    exact Or.inr (congrArg Prod.fst ht).symm
  have ht0 : 0 < (t:ℝ) := lt_of_le_of_ne t.property.1 (fun he => h0 (Subtype.ext he.symm))
  have ht1 : (t:ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun he => h1 (Subtype.ext he))
  have hp := hi t ht0 ht1
  rw [ht] at hp
  exact False.elim ((lt_irrefl _) hp)

theorem halfplaneLune_entry_of_wall_interior {l r q : ℝ}
    (γ : Path (l,(0:ℝ)) (r,(0:ℝ)))
    (hi : ∀ t : I, 0 < (t:ℝ) → (t:ℝ) < 1 → 0 < (γ t).2)
    (hlq : l < q) (hqr : q < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ Metric.ball (q,(0:ℝ)) ε,
      0 < p.2 → p ∈ halfplaneLune (Set.range γ) l r := by
  apply halfplaneLune_entry (isCompact_range γ.continuous).isClosed hlq hqr
  intro he
  rcases wall_real_point_eq_endpoint γ hi he with hh | hh
  · exact (ne_of_gt hlq) hh
  · exact hqr.ne hh

end PSS.Topology
