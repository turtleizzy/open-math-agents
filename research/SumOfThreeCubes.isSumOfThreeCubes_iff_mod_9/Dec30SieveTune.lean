import Dec30SieveSmall

/-! Choosing the cutoff between the exceptional products and the rectangular sieve estimate. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

variable {S T U : Finset ℕ}

variable {L M : ℕ}

theorem tune (L : ℕ) {J H η : ℝ} (j : 0≤ J) (h : 0< H) (v : 0<η) :
    ∃ (S : Finset ℕ) (K : ℕ), Large L S ∧ 0< K ∧
      J/K^2 + H*K*rho S^2 + rho S^2 < 3*η*rho S := by
  let t := η/(2*H)
  have b : 0< t := by unfold t; positivity
  have u : 2*H*t=η := by unfold t;field_simp
  obtain ⟨S,a,l⟩ := small_rho L (min t (min η (η*t^2/(J+1)))) (by positivity)
  let K := ⌈t/rho S⌉₊
  have y := rho_pos a.primes
  have kp : 0< K := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨r,l⟩ := lt_min_iff.mp l
  obtain ⟨m,w⟩ := lt_min_iff.mp l
  refine ⟨S,K,a,kp,?_⟩
  have q : t ≤ K*rho S := (div_le_iff₀ y).mp (Nat.le_ceil _)
  have d : K*rho S < 2*t := by
    have c : (K:ℝ)< t/rho S+1 := Nat.ceil_lt_add_one (by positivity)
    have e : (K:ℝ)-1< t/rho S := by linarith only [c]
    linarith only [r,(lt_div_iff₀ y).mp e]
  have x : J/K^2 < η*rho S := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ)< K^2)).mpr
    apply lt_of_mul_lt_mul_right _ y.le
    have t' := (lt_div_iff₀ (by positivity : 0< J+1)).mp w
    have i := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b.le q 2) v.le
    linarith only [t',i,y]
  have z : H*K*rho S^2 < η*rho S := by
    have i := mul_lt_mul_of_pos_left d h
    have e : H*(K*rho S)<η := by linarith only [u,i]
    linarith only [mul_lt_mul_of_pos_right e y]
  linarith only [x,z,mul_lt_mul_of_pos_right m y]

#print axioms tune

end

end ThreeCubesResearch.Sieve
