import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Coprime.Basic

namespace ThreeCubesResearch.PrescribedSplice
open Polynomial

/-- CRT at two endpoints, preserving the actual integral scale and all normalized
coordinate congruences. Every parameter in the resulting progression works. -/
theorem two_endpoints {ι : Type*} (F : ι → ℤ[X]) (X Y : ι → ℤ) (a b m n : ℤ)
    (ha : a≠0) (hb : b≠0) (hc : IsCoprime (a*m) (b*n))
    (h0 : ∀ i, (F i).eval 0=a*X i) (h1 : ∀ i, (F i).eval 1=b*Y i) :
    ∃ t₀ : ℤ, ∀ k : ℤ, ∃ Q : ι → ℤ,
      (∀ i, (F i).eval (t₀+k*(a*m)*(b*n))=(a*b)*Q i) ∧
      (∀ i, b*Q i ≡ X i [ZMOD m]) ∧ (∀ i, a*Q i ≡ Y i [ZMOD n]) := by
  have hab : IsCoprime a b := hc.of_mul_left_left.of_mul_right_left
  obtain ⟨u,v,bez⟩ := hc
  use u*(a*m)
  intro k
  let t := u*(a*m)+k*(a*m)*(b*n)
  have t0 : t ≡ 0 [ZMOD a*m] :=
    Int.modEq_of_dvd ⟨-u-k*(b*n),by dsimp [t]; ring⟩
  have t1 : t ≡ 1 [ZMOD b*n] :=
    Int.modEq_of_dvd ⟨v-k*(a*m),by dsimp [t]; linear_combination -bez⟩
  have e0 (i : ι) : (F i).eval t ≡ a*X i [ZMOD a*m] := by
    have e := Int.modEq_of_dvd (t0.dvd.trans (sub_dvd_eval_sub 0 t (F i)))
    rwa [h0 i] at e
  have e1 (i : ι) : (F i).eval t ≡ b*Y i [ZMOD b*n] := by
    have e := Int.modEq_of_dvd (t1.dvd.trans (sub_dvd_eval_sub 1 t (F i)))
    rwa [h1 i] at e
  have div (i : ι) : a*b ∣ (F i).eval t := hab.mul_dvd
    (((e0 i).of_mul_right m).dvd_iff.mpr (dvd_mul_right a (X i)))
    (((e1 i).of_mul_right n).dvd_iff.mpr (dvd_mul_right b (Y i)))
  choose Q hQ using div
  refine ⟨Q,hQ,?_,?_⟩
  · intro i
    apply Int.ModEq.mul_left_cancel' ha
    simpa only [hQ i,mul_assoc] using e0 i
  · intro i
    apply Int.ModEq.mul_left_cancel' hb
    simpa only [hQ i,mul_comm a b,mul_assoc] using e1 i

#print axioms two_endpoints
end ThreeCubesResearch.PrescribedSplice
