import Dec30CBNextConic

/-! Roots of the negative sextic at powers of five and simple divisibility at an arbitrarily large prime. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric NX.Toric.Six

set_option maxHeartbeats 2500000

namespace Extract

namespace Levels

def P (t : ℤ) := 8*t^6+8*t^3-1
def tangent (t : ℤ) := 24*t^2*(2*t^3+1)

theorem congr {t s m : ℤ} (h : t ≡ s [ZMOD m]) : P t ≡ P s [ZMOD m] := by
  exact (((h.pow 6).mul_left 8).add ((h.pow 3).mul_left 8)).sub (Int.ModEq.refl 1)

theorem expand (t i : ℤ) : ∃ z, P (t+i)=P t+i*tangent t+i^2*z := by
  refine ⟨8*(15*t^4+20*t^3*i+15*t^2*i^2+6*t*i^3+i^4+3*t+i),?_⟩
  unfold P tangent
  ring

theorem five (k : ℕ) : ∃ t : ℤ, t%5=2 ∧ (5:ℤ)^(k+1) ∣ P t := by
  induction k with
  | zero => exact ⟨2,by decide,by unfold P;decide⟩
  | succ k h =>
    obtain ⟨t,j,a,b⟩ := h
    have u : t ≡ 2 [ZMOD 5] := by unfold Int.ModEq;norm_num;exact j
    have g : tangent t ≡ tangent 2 [ZMOD 5] :=
      ((u.pow 2).mul_left 24).mul (((u.pow 3).mul_left 2).add (Int.ModEq.refl 1))
    have m : tangent t%5=2 := by unfold Int.ModEq at g;exact g
    obtain ⟨z,e⟩ := expand t (2*a*5^(k+1))
    refine ⟨t+2*a*5^(k+1),?_,?_⟩
    · rw [pow_succ,←mul_assoc]
      omega
    obtain ⟨j,l⟩ : 5 ∣ 1+2*tangent t := by omega
    refine ⟨a*j+4*a^2*5^k*z,?_⟩
    rw [e,b,pow_succ _ (k+1),pow_succ _ k]
    linear_combination a*5^k*5*l

theorem simple {p t : ℤ} (lp : 9<p) (hit : p∣P t) :
    ∃ a : ℤ, p ∣ P a ∧ ¬p^2 ∣ P a := by
  by_cases h : p^2 ∣ P t
  · obtain ⟨z,g⟩ := expand t p
    refine ⟨t+p,?_,?_⟩
    · obtain ⟨i,f⟩ := hit
      exact ⟨i+tangent t+p*z,by linear_combination g+f⟩
    intro j
    obtain ⟨x,b⟩ := j
    obtain ⟨y,c⟩ := h
    have t₀ : tangent t=p*(x-y-z) := by
      apply mul_left_cancel₀ (show p≠0 by omega)
      linear_combination b-g-c
    obtain ⟨i,f⟩ := hit
    have k : p ∣ (9:ℤ) := by
      refine ⟨2*t*(2*t^3+1)*(t^3+1)*(x-y-z)-3*i*(P t+4),?_⟩
      unfold tangent at t₀
      unfold P at f ⊢
      linear_combination 2*t*(2*t^3+1)*(t^3+1)*t₀-3*(8*t^6+8*t^3-1+4)*f
    exact lp.not_ge (Int.le_of_dvd (by decide) k)
  exact ⟨t,hit,h⟩

theorem new_prime (H : ℕ) :
    ∃ (p : ℕ) (a : ℤ), p.Prime ∧ H<p ∧ (p:ℤ) ∣ P a ∧ ¬(p:ℤ)^2 ∣ P a := by
  let j := H+10
  let t : ℤ := j.factorial
  have ht : 1 ≤ t := by unfold t; exact_mod_cast Nat.factorial_pos j
  have h : 1<P t := by
    have i : 1 ≤ t^3 := one_le_pow₀ ht
    unfold P
    nlinarith [sq_nonneg (t^3)]
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd (show (P t).natAbs≠1 by omega)
  have di := Int.natCast_dvd.mpr d
  have big : j<p := by
    by_contra! v
    have q : (p:ℤ) ∣ t := Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos v)
    have z := dvd_sub (dvd_mul_of_dvd_left q (8*t^5+8*t^2)) di
    rw [show t*(8*t^5+8*t^2)-P t=1 by unfold P;ring] at z
    exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one z
  unfold j at big
  obtain ⟨a,f,g⟩ := simple (by omega) di
  exact ⟨p,a,hp,by omega,f,g⟩

#print axioms five
#print axioms new_prime
end Levels

end Extract

end ThreeCubesResearch.Bridge
