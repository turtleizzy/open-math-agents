import Dec29BlockEliminate

/-! A single large prime power absorbs both the bounded multiplier and the fifth power. -/
namespace ThreeCubesResearch.Block

open Stride

variable {p h j r : ℕ} {k x u D : ℤ}

theorem cancel (hp : p.Prime) (a : (p:ℤ)^h∣k*x) (nz : k≠0)
    (s : |k| *(p:ℤ)^r < (p:ℤ)^h) :
    (p:ℤ)^r ∣ x := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases e : x=0
  · simp [e]
  have q : padicValInt p k+r < h := by
    by_contra! t
    have d : (p:ℤ)^padicValInt p k ∣ k := padicValInt_dvd _
    have z : (p:ℤ)^padicValInt p k ≤ |k| :=
      Int.le_of_dvd (abs_pos.mpr nz) ((dvd_abs ..).mpr d)
    exact s.not_ge ((pow_le_pow_right₀ (by exact_mod_cast hp.one_le) t).trans
      (by rw [pow_add];exact mul_le_mul_of_nonneg_right z (by positivity)))
  rw [padicValInt_dvd_iff,padicValInt.mul nz e] at a
  rw [padicValInt_dvd_iff]
  have := mul_ne_zero nz e
  omega

theorem numerator {c l : ℤ} (hp : p.Prime) (pd : (p:ℤ)^r ∣ D)
    (large : 2^(j/4) ≤ p^h) (s : Bits (j/100) l)
    (w : Bits (j/100) c) (q : Bits (j/100) ((p:ℤ)^r)) (j0 : 100 ≤ j)
    (nl : l≠0) (nc : c≠0)
    (v : (p:ℤ)^h ∣ l*c*(u-D*x)^5) : (p:ℤ)^r ∣ u := by
  have t : |l*c| *(p:ℤ)^(r*5) < (p:ℤ)^h := by
    have b := (s.mul w).mul (q.pow 5)
    unfold Bits at b
    rw [abs_mul,abs_of_nonneg (show 0 ≤ ((p:ℤ)^r)^5 by positivity),←pow_mul] at b
    exact (b.trans_lt (pow_lt_pow_right₀ (by decide : (1:ℤ)<2)
      (show j/100+j/100+j/100*5 < j/4 by omega))).trans_le (by exact_mod_cast large)
  have m := cancel hp v (mul_ne_zero nl nc) t
  rw [pow_mul,IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (5:ℕ)≠0)] at m
  exact (dvd_sub_left (dvd_mul_of_dvd_left pd x)).mp m

#print axioms cancel
#print axioms numerator

end ThreeCubesResearch.Block
