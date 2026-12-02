import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

/-! Lifting a unit value of a homogeneous cubic through prime powers by
multiplying both parameters by one scalar. At three the initial
congruence is modulo nine. -/
namespace ThreeCubesResearch.CubicResidueLifts

private theorem coprime_of_one {p s : ℤ} (h : p∣s-1) : IsCoprime p s := by
  obtain ⟨u,hu⟩ := h; exact ⟨-u,1,by linear_combination hu⟩

theorem away_three {p : ℕ} (hp : p.Prime) (hp3 : p≠3) {f r : ℤ}
    (hf : IsCoprime (p:ℤ) f) (hr : (p:ℤ)∣r-f) (k : ℕ) :
    ∃ s : ℤ, (p:ℤ)∣s-1 ∧ (p:ℤ)^(k+1)∣r-f*s^3 := by
  induction k with
  | zero => exact ⟨1,by simp,by simpa using hr⟩
  | succ k ih =>
    obtain ⟨s,hs,L,hL⟩ := ih
    have h3 : IsCoprime (p:ℤ) 3 := by
      apply (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).coprime_iff_not_dvd.2
      intro h
      have hp' : p∣3 := by exact_mod_cast h
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 hp')
    obtain ⟨a,b,eb⟩ := (h3.mul_right hf).mul_right ((coprime_of_one hs).pow_right (n:=2))
    let u := (p:ℤ)^k
    let v := b*L
    have step : r-f*s^3=(p:ℤ)*u*L := by simpa [u,pow_succ,mul_comm,mul_left_comm,mul_assoc] using hL
    refine ⟨s+p*u*v,?_,?_⟩
    · obtain ⟨z,hz⟩ := hs; exact ⟨z+u*v,by linear_combination hz⟩
    · refine ⟨a*L-3*f*s*u*v^2-f*p*u^2*v^3,?_⟩
      rw [show (p:ℤ)^(k+1+1)=p^2*u by dsimp [u]; ring]
      dsimp only [v]
      linear_combination step-(p:ℤ)*u*L*eb

theorem at_three {f r : ℤ} (hf : IsCoprime (3:ℤ) f) (hr : 9∣r-f) (k : ℕ) :
    ∃ s : ℤ, 3∣s-1 ∧ (3:ℤ)^(k+2)∣r-f*s^3 := by
  induction k with
  | zero => exact ⟨1,by simp,by simpa using hr⟩
  | succ k ih =>
    obtain ⟨s,hs,L,hL⟩ := ih
    obtain ⟨a,b,eb⟩ := hf.mul_right ((coprime_of_one hs).pow_right (n:=2))
    let u := (3:ℤ)^k
    let v := b*L
    have step : r-f*s^3=9*u*L := by
      rw [show (3:ℤ)^(k+2)=9*u by dsimp [u]; ring] at hL; exact hL
    refine ⟨s+3*u*v,?_,?_⟩
    · obtain ⟨z,hz⟩ := hs; exact ⟨z+u*v,by linear_combination hz⟩
    · refine ⟨a*L-f*s*u*v^2-f*u^2*v^3,?_⟩
      rw [show (3:ℤ)^(k+1+2)=27*u by dsimp [u]; ring]
      dsimp only [v]
      linear_combination step-9*u*L*eb

end ThreeCubesResearch.CubicResidueLifts
