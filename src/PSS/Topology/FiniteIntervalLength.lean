module

public import PSS.Topology.MeshAngleSum

@[expose] public section

noncomputable section
namespace PSS.Topology

/-- A finite collection of disjoint open real intervals has total length
at most the length of the containing interval. No measure theory is needed. -/
theorem finite_disjoint_interval_length_le {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (L U : ℝ) (hLU : L ≤ U)
    (hb : ∀ i ∈ S, L ≤ a i ∧ a i ≤ b i ∧ b i ≤ U)
    (hd : (↑S : Set ι).PairwiseDisjoint (fun i => Set.Ioo (a i) (b i))) :
    ∑ i ∈ S, (b i-a i) ≤ U-L := by
  classical
  induction S using Finset.strongInductionOn generalizing L U
  rename_i S ih
  by_cases hS : S.Nonempty
  · by_cases hz : ∃ i ∈ S, a i = b i
    · obtain ⟨i,hi,he⟩ := hz
      have h := ih (S.erase i) (Finset.erase_ssubset hi) L U hLU
        (fun j hj => hb j (Finset.mem_of_mem_erase hj))
        (fun j hj k hk hjk => hd (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk)
      rw [← Finset.sum_erase_add S (fun j => b j-a j) hi,he,sub_self,add_zero]
      exact h
    · obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S a hS
      have hpos (j : ι) (hj : j ∈ S) : a j < b j :=
        lt_of_le_of_ne (hb j hj).2.1 (fun h => hz ⟨j,hj,h⟩)
      have hright (j : ι) (hj : j ∈ S.erase i) : b i ≤ a j := by
        have hj' := Finset.mem_of_mem_erase hj
        by_contra! hn
        let x := (a j + min (b i) (b j))/2
        have hx1 : a j < x := by dsimp [x]; linarith [lt_min hn (hpos j hj')]
        have hx2 : x < min (b i) (b j) := by dsimp [x]; linarith [lt_min hn (hpos j hj')]
        exact (Set.disjoint_left.mp (hd hi hj' (Finset.ne_of_mem_erase hj).symm))
          ⟨(hmin j hj').trans_lt hx1,hx2.trans_le (min_le_left _ _)⟩
          ⟨hx1,hx2.trans_le (min_le_right _ _)⟩
      have h := ih (S.erase i) (Finset.erase_ssubset hi) (b i) U (hb i hi).2.2
        (fun j hj => ⟨hright j hj,(hb j (Finset.mem_of_mem_erase hj)).2⟩)
        (fun j hj k hk hjk => hd (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk)
      rw [← Finset.sum_erase_add S (fun j => b j-a j) hi]
      linarith [(hb i hi).1]
  · have h0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [h0,sub_nonneg.mpr hLU]

end PSS.Topology
