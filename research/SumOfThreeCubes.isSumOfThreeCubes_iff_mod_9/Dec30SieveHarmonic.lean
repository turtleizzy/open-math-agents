import Dec30SieveCover

/-! The reciprocal mass of the squarefree moduli is at least a quarter of the logarithm. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

def indices (R : ℕ) := (Icc 1 R).filter Squarefree

def weight (R : ℕ) : ℝ := ∑ i ∈ indices R, 1/(i:ℝ)

theorem index (i : ℕ) : i ∈ indices R ↔ (1≤ i ∧ i≤ R) ∧ Squarefree i := by
  simp [indices]

theorem index_count (R : ℕ) : (indices R).card≤ R := by
  exact (card_filter_le _ _).trans (by simp)

theorem lost (h : 2≤ R) :
    ∑ d ∈ Icc 1 R with ¬Squarefree d, 1/(d:ℝ) ≤
      3/4 * ∑ d ∈ Icc 1 R, 1/(d:ℝ) := by
  let B := Icc 2 R ×ˢ Icc 1 R
  let V := fun x : ℕ × ℕ => (1/(x.1:ℝ)^2)*(1/(x.2:ℝ))
  refine le_trans (cover (t:=B) (fun x => x.1*x.1*x.2) _ V
    (by intro x _; unfold V; positivity) ?_) ?_
  · intro d hd
    obtain ⟨a,b⟩ := mem_filter.mp hd
    obtain ⟨u,v⟩ := mem_Icc.mp a
    rw [Nat.squarefree_iff_prime_squarefree] at b
    push Not at b
    obtain ⟨p,hp,hg⟩ := b
    obtain ⟨k,e⟩ := hg
    have pd : p ∣ d := by rw [e];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have kd : k ∣ d := by rw [e];exact dvd_mul_left _ _
    have k0 : 1≤ k := by by_contra! t; rw [show k=0 by omega,mul_zero] at e;omega
    refine ⟨(p,k),mem_product.mpr ⟨mem_Icc.mpr ⟨hp.two_le,(Nat.le_of_dvd u pd).trans v⟩,
      mem_Icc.mpr ⟨k0,(Nat.le_of_dvd u kd).trans v⟩⟩,e.symm,?_⟩
    rw [e]
    simp [V,pow_two,mul_comm,mul_assoc]
  · unfold B V
    rw [sum_product]
    simp only [←Finset.mul_sum,←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (square_sum h) (by positivity)

theorem weight_lower (h : 2≤ R) : Real.log R ≤ 4*weight R := by
  have u : Real.log R ≤ ∑ d ∈ Icc 1 R, 1/(d:ℝ) := by
    apply (Real.log_le_log (show 0<(R:ℝ) by exact_mod_cast (show 0< R by omega))
      (show (R:ℝ)≤↑(R+1:ℕ) by exact_mod_cast (Nat.le_succ R))).trans
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
      using log_add_one_le_harmonic R
  unfold weight indices
  linarith only [u,lost h,Finset.sum_filter_add_sum_filter_not (Icc 1 R) Squarefree
    (fun d => 1/(d:ℝ))]

#print axioms weight_lower

end

end ThreeCubesResearch.Sieve
