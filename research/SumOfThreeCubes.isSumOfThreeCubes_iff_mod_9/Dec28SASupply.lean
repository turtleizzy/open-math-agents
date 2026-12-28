import Dec28SARes
import Dec28SASplit

/-! Unbounded split primes with a root of the second sextic, for every level. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra.Supply

open CRSplit

variable {n t : ℤ} {p : ℕ}

theorem avoid (ha : n ≠ 0) (hp : n.natAbs < p) : ¬ (p:ℤ) ∣ n := by
  intro hd
  have h : p ∣ n.natAbs := Int.natCast_dvd.mp hd
  exact hp.not_ge (Nat.le_of_dvd (by omega) h)

theorem prime_root (pp : p.Prime) (gt : 3 < p) (h₁ : ¬ (p:ℤ) ∣ exceptional₁ n)
    (h₂ : ¬ (p:ℤ) ∣ exceptional₂ n) (hd : (p:ℤ) ∣ norm n t) :
    p%3=1 ∧ ∃ k : ℤ, (p:ℤ) ∣ Atwo n k := by
  let _ : Fact p.Prime := ⟨pp⟩
  obtain ⟨ht,hu⟩ := prime_two_three pp gt
  let N := (n:ZMod p)
  let T := (t:ZMod p)
  have h : norm N T = 0 := by
    simpa [norm,re,im,a,b,N,T] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  have hI : im N T ≠ 0 := by
    intro hi
    have hr : re N T=0 := by
      apply (pow_eq_zero_iff (by decide : 2≠0)).mp
      unfold norm at h
      simpa [hi] using h
    rcases common_zero ht hu hr hi with h₀|h₀
    · exact cast_ne h₁ (by simpa [exceptional₁,N] using h₀)
    exact cast_ne h₂ (by simpa [exceptional₂,N] using h₀)
  let j := -re N T/im N T
  have hj : j^2 = -3 := by
    unfold j
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero 2 hI)).mpr
    unfold norm at h
    linear_combination h
  constructor
  · have cp : IsCoprime (p:ℤ) 6 := (Nat.prime_iff_prime_int.mp pp).coprime_iff_not_dvd.mpr
      (by
        intro d
        have dh : p ∣ 2*3 := by exact_mod_cast d
        rcases pp.dvd_mul.mp dh with dg|dg
        · have := Nat.le_of_dvd (by decide : 0 < 2) dg; omega
        have := Nat.le_of_dvd (by decide : 0 < 3) dg; omega)
    have h₀ : (p:ℤ) ∣ (j.val:ℤ)^2+3 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [ZMod.natCast_zmod_val,hj]
      ring
    exact split_of_sqrt cp h₀ p pp (dvd_refl _)
  refine ⟨(T+j).val,(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
  unfold Atwo
  push_cast
  rw [ZMod.natCast_zmod_val,evaluate N T j hj]
  unfold j
  rw [div_mul_cancel₀ _ hI,add_neg_cancel]

theorem prime_supply (n : ℤ) (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ p%3=1 ∧ ∃ y : ℤ, (p:ℤ) ∣ Atwo n y := by
  let M := max B (max 3 (max (exceptional₁ n).natAbs (exceptional₂ n).natAbs))
  obtain ⟨p,pp,hp,t,ht⟩ := norm_prime n M
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hp
  obtain ⟨gt,h₃⟩ := max_lt_iff.mp h₂
  obtain ⟨g₁,g₂⟩ := max_lt_iff.mp h₃
  exact ⟨p,pp,h₁,prime_root pp gt (avoid (exceptional₁_ne n) g₁) (avoid (exceptional₂_ne n) g₂) ht⟩

#print axioms prime_root
#print axioms prime_supply

end ThreeCubesResearch.CubicBalance.SkewAlgebra.Supply
