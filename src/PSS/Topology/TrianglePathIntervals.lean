module

public import PSS.Topology.MeshLinearResources

@[expose] public section
noncomputable section
namespace PSS.Topology

def triangleMargin (A B C : Point) (hd : triangleDet A B C ≠ 0) (z : Point) : ℝ :=
  min (min (triangleChart A B C hd z).1 (triangleChart A B C hd z).2)
    (1-(triangleChart A B C hd z).1-(triangleChart A B C hd z).2)

theorem triangleMargin_continuous (A B C : Point) (hd : triangleDet A B C ≠ 0) :
    Continuous (triangleMargin A B C hd) := by
  unfold triangleMargin
  exact ( (triangleChart A B C hd).continuous.fst.min (triangleChart A B C hd).continuous.snd).min
    ((continuous_const.sub (triangleChart A B C hd).continuous.fst).sub (triangleChart A B C hd).continuous.snd)

theorem triangleMargin_pos_iff (A B C z : Point) (hd : triangleDet A B C ≠ 0) :
    0 < triangleMargin A B C hd z ↔ z ∈ openTriangle A B C := by
  rw [mem_openTriangle_iff_chart A B C z hd]
  unfold triangleMargin
  simp only [lt_min_iff]
  constructor
  · rintro ⟨⟨hx,hy⟩,hz⟩
    exact ⟨hx,hy,by linarith⟩
  · rintro ⟨hx,hy,hz⟩
    exact ⟨⟨hx,hy⟩,by linarith⟩

theorem triangleMargin_nonneg_iff (A B C z : Point) (hd : triangleDet A B C ≠ 0) :
    0 ≤ triangleMargin A B C hd z ↔ z ∈ closedTriangle A B C hd := by
  unfold triangleMargin closedTriangle
  simp only [le_min_iff,Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨hx,hy⟩,hz⟩
    exact ⟨hx,hy,by linarith⟩
  · rintro ⟨hx,hy,hz⟩
    exact ⟨⟨hx,hy⟩,by linarith⟩

theorem triangleMargin_zero_iff (A B C z : Point) (hd : triangleDet A B C ≠ 0) :
    triangleMargin A B C hd z = 0 ↔ z ∈ triangleBoundary A B C := by
  rw [show triangleBoundary A B C = closedTriangle A B C hd \ openTriangle A B C from
    (closedTriangle_diff_openTriangle _ _ _ hd).symm]
  rw [Set.mem_diff,← triangleMargin_nonneg_iff A B C z hd,← triangleMargin_pos_iff A B C z hd]
  constructor
  · intro h; rw [h]; simp
  · rintro ⟨h1,h2⟩; linarith

/-- Continuous paths cannot change triangle membership without
meeting its actual boundary. Applicable to any parameter interval. -/
theorem triangle_membership_constant {S : Set ℝ} (hS : IsPreconnected S)
    (f : ℝ → Point) (hf : Continuous f) (A B C : Point) (hd : triangleDet A B C ≠ 0)
    (havoid : ∀ t ∈ S, f t ∉ triangleBoundary A B C)
    {s : ℝ} (hs : s ∈ S) (hin : f s ∈ openTriangle A B C) :
    ∀ t ∈ S, f t ∈ openTriangle A B C := by
  let g := triangleMargin A B C hd ∘ f
  have hg : Continuous g := (triangleMargin_continuous A B C hd).comp hf
  have hgs : 0 < g s := (triangleMargin_pos_iff _ _ _ _ hd).mpr hin
  intro t ht
  by_contra hnot
  have hgt : g t ≤ 0 := le_of_not_gt (fun h => hnot ((triangleMargin_pos_iff _ _ _ _ hd).mp h))
  obtain ⟨u,hu,he⟩ := hS.intermediate_value ht hs hg.continuousOn
    (show (0:ℝ) ∈ Set.Icc (g t) (g s) from ⟨hgt,hgs.le⟩)
  exact havoid u hu ((triangleMargin_zero_iff _ _ _ _ hd).mp he)

theorem exists_triangle_boundary_between (f : ℝ → Point) (hf : Continuous f)
    (A B C : Point) (hd : triangleDet A B C ≠ 0) {s t : ℝ} (hst : s < t)
    (hin : f s ∈ openTriangle A B C) (hout : f t ∉ closedTriangle A B C hd) :
    ∃ u ∈ Set.Ioo s t, f u ∈ triangleBoundary A B C := by
  let g := triangleMargin A B C hd ∘ f
  have hg : Continuous g := (triangleMargin_continuous A B C hd).comp hf
  have hgs : 0 < g s := (triangleMargin_pos_iff _ _ _ _ hd).mpr hin
  have hgt : g t < 0 := lt_of_not_ge (fun h => hout ((triangleMargin_nonneg_iff _ _ _ _ hd).mp h))
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hst.le hg.continuousOn
    (show (0:ℝ) ∈ Set.Icc (g t) (g s) from ⟨hgt.le,hgs.le⟩)
  refine ⟨u,⟨lt_of_le_of_ne hu.1 ?_,lt_of_le_of_ne hu.2 ?_⟩,
    (triangleMargin_zero_iff _ _ _ _ hd).mp he⟩
  · intro h; rw [h] at hgs; linarith
  · intro h; rw [← h] at hgt; linarith

theorem triangle_closed_interval_of_open_interval (f : ℝ → Point) (hf : Continuous f)
    (A B C : Point) (hd : triangleDet A B C ≠ 0) {s t : ℝ} (hst : s < t)
    (hin : ∀ u ∈ Set.Ioo s t, f u ∈ openTriangle A B C) :
    ∀ u ∈ Set.Icc s t, f u ∈ closedTriangle A B C hd := by
  have hm : Set.MapsTo f (Set.Ioo s t) (closedTriangle A B C hd) :=
    fun u hu => openTriangle_subset_closedTriangle _ _ _ hd (hin u hu)
  have hc := hm.closure hf
  rw [closure_Ioo hst.ne,(closedTriangle_closed _ _ _ hd).closure_eq] at hc
  exact hc

end PSS.Topology
