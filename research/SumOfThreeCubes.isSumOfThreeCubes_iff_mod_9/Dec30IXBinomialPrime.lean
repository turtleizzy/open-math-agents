import Dec30IXBinomial

/-! Excluding nonzero rational roots of a binomial tail by reduction at one large prime. -/
namespace ThreeCubesResearch.IX.Binomial

open Polynomial Finset

variable {n k : ℕ} {z : ℤ}

theorem high_eval (n k : ℕ) (z : ℤ) :
    eval z (high n k) = (z+1)^n - ∑ j ∈ range k, (n.choose j : ℤ)*z^j := by
  simp only [high, eval_sub, eval_pow, eval_add, eval_X, eval_one,
    eval_finsetSum, eval_mul, eval_natCast]

theorem high_bound (hk : k ≤ n) (hz : eval z (high n k)=0)
    (h1 : 1 ≤ |z|) : |z+1|^n ≤ 2^n*|z|^k := by
  rw [high_eval, sub_eq_zero] at hz
  rw [← abs_pow,hz]
  apply (abs_sum_le_sum_abs _ _).trans
  have hs : ∑ j ∈ range k, (n.choose j : ℤ) ≤ 2^n := by
    have ht : ∑ j ∈ range (n+1), (n.choose j : ℤ) = 2^n := by
      exact_mod_cast Nat.sum_range_choose n
    rw [← ht]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (show k ≤ n+1 by omega))
      (fun _ _ _ => by positivity)
  apply LE.le.trans _ (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ |z|^k))
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0:ℤ) ≤ n.choose i)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h1 (mem_range.mp hi).le) (by positivity)

theorem high_small (hn : 0 < n) (hk : 2*k ≤ n)
    (hz : eval z (high n k)=0) : |z| ≤ 5 := by
  by_contra! h
  have h1 : 1 ≤ |z| := by omega
  have hh : (4*|z|)^n < (|z+1|^2)^n := by
    apply pow_lt_pow_left₀ _ (by positivity) hn.ne'
    have h2 : |z|-1 ≤ |z+1| := by
      have ht := abs_add_le (z+1) (-1)
      rw [show z+1+ -1=z by ring, abs_neg, abs_one] at ht
      omega
    nlinarith only [h,h2, sq_nonneg (|z|-6), mul_nonneg
      (sub_nonneg.mpr h2) (by omega : 0 ≤ |z+1|+(|z|-1))]
  have h3 : (|z+1|^n)^2 ≤ (2^n*|z|^k)^2 :=
    pow_le_pow_left₀ (by positivity) (high_bound (by omega) hz h1) 2
  rw [← pow_mul |z+1|, mul_comm n 2, pow_mul, mul_pow, ← pow_mul (2:ℤ) n 2,
    mul_comm n 2, pow_mul (2:ℤ), ← pow_mul |z|] at h3
  rw [mul_pow, show (4:ℤ) = 2^2 by norm_num] at hh
  exact (not_le.mpr hh) (h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1
    (by omega : k*2 ≤ n)) (by positivity)))

#print axioms high_eval
#print axioms high_bound
#print axioms high_small

theorem high_mod {p : ℕ} [Fact p.Prime] (he : p ≤ n)
    (h1 : n-p < k) (h2 : k ≤ p) (hz : eval z (high n k)=0) :
    (z : ZMod p) = 0 ∨ (z : ZMod p)+1=0 := by
  rw [high_eval, sub_eq_zero] at hz
  let x : ZMod p := z
  have hz' : (x+1)^n = ∑ j ∈ range k, (n.choose j:ZMod p)*x^j := by
    have hcast := congrArg (Int.castRingHom (ZMod p)) hz
    simpa only [map_pow,map_add,map_one,map_sum,map_mul,map_natCast,Int.coe_castRingHom,x] using hcast
  have h3 : ∀ j ∈ range k, (n.choose j:ZMod p) = ((n-p).choose j:ZMod p) := by
    intro j hj
    have hj' : j < p := (mem_range.mp hj).trans_le h2
    have ht : n%p=n-p := by rw [Nat.mod_eq_sub_mod he, Nat.mod_eq_of_lt (by omega : n-p < p)]
    rw [ZMod.natCast_eq_natCast_iff]
    simpa only [ht, Nat.div_eq_of_lt hj', Nat.mod_eq_of_lt hj', Nat.choose_zero_right,mul_one]
      using (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=n) (k:=j) (p:=p))
  have hl : (x+1)^n=(x+1)^(n-p) := by
    rw [hz', add_pow x 1 (n-p)]
    simp only [one_pow,mul_one]
    symm
    calc
      _ = ∑ j ∈ range (n-p+1), ((n-p).choose j:ZMod p)*x^j := by
        apply sum_congr rfl
        intro j hj
        ring
      _ = ∑ j ∈ range k, ((n-p).choose j:ZMod p)*x^j := by
        apply sum_subset (range_mono (by omega))
        intro j hj hj'
        rw [Nat.choose_eq_zero_of_lt (by simp at hj'; omega : n-p < j), Nat.cast_zero,zero_mul]
      _ = _ := by
        apply sum_congr rfl
        exact fun j hj => by rw [h3 j hj]
  have hh : (x+1)^p * (x+1)^(n-p) = (x+1)^(n-p) := by
    rw [← pow_add, Nat.add_sub_of_le he, hl]
  rw [add_pow_char,one_pow,add_mul,one_mul] at hh
  have h0 : x^p * (x+1)^(n-p)=0 := add_right_cancel (hh.trans (zero_add _).symm)
  exact (mul_eq_zero.mp h0).imp (fun h => eq_zero_of_pow_eq_zero h) (fun h => eq_zero_of_pow_eq_zero h)

theorem high_rational {p : ℕ} (hp : p.Prime) (hp' : 6 < p)
    (he : p ≤ n) (hk' : n-p < k) (hk : 2*k ≤ n)
    {x : ℚ} (hx : x ≠ 0) : aeval x (high n k) ≠ 0 := by
  intro hz
  let : Fact p.Prime := ⟨hp⟩
  have h1 := high_simple (by omega) (by omega) hx hz
  have hi : IsIntegral ℤ x := ⟨high n k, high_monic (by omega) (by omega), hz⟩
  obtain ⟨z,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [aeval_def, eval₂_at_apply] at hz
  have h0 : eval z (high n k) = 0 := (map_eq_zero_iff _
    (IsFractionRing.injective ℤ ℚ)).mp hz
  have hs := high_small (by omega) hk h0
  have hh := abs_le.mp hs
  rcases high_mod (p:=p) he hk' (by omega) h0 with h|h
  · have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    have h' : z = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    exact hx (by rw [h', map_zero])
  have hd : (p:ℤ) ∣ z+1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
    rw [Int.cast_add,Int.cast_one,h])
  have h' : z+1 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  exact h1.1 (by rw [← map_one (algebraMap ℤ ℚ),← map_add,h',map_zero])

#print axioms high_mod
#print axioms high_rational

end ThreeCubesResearch.IX.Binomial
