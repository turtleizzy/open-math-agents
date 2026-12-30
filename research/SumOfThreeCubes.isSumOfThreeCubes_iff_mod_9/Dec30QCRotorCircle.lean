import Dec30QCRotorCore

/-! A full circle grid from any point of the specified additive order. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable {k m : ℕ} {ε : ℝ}


theorem circle_bound (r : ℝ) : ‖(↑r : T)‖ ≤ |r| :=
  QuotientAddGroup.norm_mk_le_norm (m:=r)

theorem circle_lift (t : T) : ∃ r : ℝ, (↑r : T) = t ∧ |r| = ‖t‖ := by
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective t
  refine ⟨r - round r, ?_,?_⟩
  · rw [AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
    exact ⟨round r, by simp⟩
  · simp [AddCircle.norm_eq]

theorem circle_approx (hk : 0 < k) (t : T) :
    ∃ z : T, k • z = 0 ∧ dist z t ≤ 1 / (k:ℝ) := by
  obtain ⟨r,rfl,_⟩ := circle_lift t
  let a : ℤ := round (k * r)
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨↑((a:ℝ)/k),?_,?_⟩
  · rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    refine ⟨a,?_⟩
    rw [nsmul_eq_mul, zsmul_eq_mul, mul_div_cancel₀ _ kp.ne', mul_one]
  · rw [dist_eq_norm, ← AddCircle.coe_sub]
    apply (circle_bound _).trans
    rw [div_sub' kp.ne', abs_div, abs_of_pos kp]
    apply div_le_div_of_nonneg_right _ kp.le
    dsimp [a]
    rw [abs_sub_comm]
    exact (abs_sub_round _).trans (by norm_num)

theorem circle_order_grid (hk : 0 < k) {z : T} (hz : addOrderOf z = k)
    (w : T) (hw : k • w = 0) : ∃ j < k, j • z = w := by
  classical
  let R := Finset.range k
  let f : ℕ → T := fun j => j • z
  let g : ℕ → T := fun j => ↑((j:ℝ) / k * (1:ℝ))
  have core : ∀ t : T, k • t = 0 → t ∈ R.image g := by
    intro t ht
    obtain ⟨j,hj,e⟩ := (AddCircle.nsmul_eq_zero_iff hk).mp ht
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,e⟩
  have mono : R.image f ⊆ R.image g := by
    intro t ht
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    apply core
    have h : k • z = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq hz)
    rw [show f j = j • z by rfl, smul_comm, h, smul_zero]
  have aux : ∀ i j : ℕ, i < k → j ≤ i → f i = f j → i ≤ j := by
    intro i j hi hj eq
    have h : k ∣ i-j := by
      rw [← hz, addOrderOf_dvd_iff_nsmul_eq_zero]
      apply add_right_cancel (b:=j • z)
      rw [← add_smul, Nat.sub_add_cancel hj, zero_add]
      exact eq
    have := Nat.eq_zero_of_dvd_of_lt h (by omega)
    omega
  have hinj : Set.InjOn f ↑R := by
    intro i hi j hj eq
    simp only [R, Finset.mem_coe, Finset.mem_range] at hi hj
    rcases le_total i j with h | h
    · exact le_antisymm h (aux j i hj h eq.symm)
    · exact le_antisymm (aux i j hi h eq) h
  have same := Finset.eq_of_subset_of_card_le mono (by
    rw [Finset.card_image_iff.mpr hinj]
    exact Finset.card_image_le)
  have hw' := core w hw
  rw [← same] at hw'
  obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hw'
  exact ⟨j,Finset.mem_range.mp hj,e⟩

theorem circle_grid (hk : 0 < k) {z : T} (hz : addOrderOf z = k) (t : T) :
    ∃ j < k, dist (j • z) t ≤ 1 / (k:ℝ) := by
  obtain ⟨w,hw,h⟩ := circle_approx hk t
  obtain ⟨j,hj,rfl⟩ := circle_order_grid hk hz w hw
  exact ⟨j,hj,h⟩

#print axioms circle_grid

end
end Rotor

end ThreeCubesResearch.QC
