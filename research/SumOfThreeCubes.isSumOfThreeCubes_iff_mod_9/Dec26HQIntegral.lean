import Dec26HQGeneral
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int

/-! Integral specializations of quartic-coordinate polynomial families.
The multiplier P need not be positive or coprime to the level. -/
namespace ThreeCubesResearch.QuarticTrace
open Polynomial
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem val_hard {n : ℤ} (hn : n%9=3 ∨ n%9=6) : padicValRat 3 (n:ℚ)=1 := by
  have h1 : (3:ℤ)^1 ∣ n := by norm_num; omega
  have h2 : ¬(3:ℤ)^2 ∣ n := by norm_num; omega
  have lo := (padicValInt_dvd_iff (p:=3) 1 n).mp h1
  have hi := mt (padicValInt_dvd_iff (p:=3) 2 n).mpr h2
  rw [padicValRat.of_int]
  omega

theorem consequence {n P x y z : ℤ} (hn : n%9=3 ∨ n%9=6)
    (he : z^3+P*(x^2-x*y+y^2)=n) (h : 3 ∣ P ∨ 3 ∣ x+y) :
    3 ∣ z ∧ ¬3 ∣ x+y-P ∧ ¬9 ∣ x^3+y^3+z^3-n := by
  let q := x^2-x*y+y^2
  have hq : q=(x+y)^2-3*(x*y) := by unfold q;ring
  have nh : ¬9 ∣ n := by omega
  have hp : 3 ∣ P*q := by
    rcases h with h|h
    · exact dvd_mul_of_dvd_left h _
    · apply dvd_mul_of_dvd_right
      rw [hq]
      exact dvd_sub (dvd_pow h (by decide)) (dvd_mul_right _ _)
  have hz : 3 ∣ z := Int.prime_three.dvd_of_dvd_pow (show 3 ∣ z^3 by
    rw [show z^3=n-P*q by unfold q;linear_combination he]
    exact dvd_sub (by omega) hp)
  have hz₃ : 9 ∣ z^3 := by
    obtain ⟨a,ha⟩ := hz
    exact ⟨3*a^3,by rw [ha];ring⟩
  have low : ¬9 ∣ P*q := by
    intro h₀
    apply nh
    rw [←he]
    exact dvd_add hz₃ h₀
  have gap : ¬3 ∣ x+y-P := by
    intro g
    have hn₁ : 3 ∣ P := by omega
    have hn₂ : 3 ∣ x+y := by omega
    have hn₃ : 3 ∣ q := by rw [hq]; exact dvd_sub (dvd_pow hn₂ (by decide)) (dvd_mul_right _ _)
    exact low (mul_dvd_mul hn₁ hn₃)
  refine ⟨hz,gap,?_⟩
  rw [show x^3+y^3+z^3-n=(x+y-P)*q by unfold q;linear_combination he]
  intro g
  have hp₁ : IsCoprime ((3:ℤ)^2) (x+y-P) := (Int.prime_three.coprime_iff_not_dvd.mpr gap).pow_left
  exact low (dvd_mul_of_dvd_right (hp₁.dvd_of_dvd_mul_left g) _)

/-- At a hard level every integral specialization has the third
coordinate divisible by three. Even the congruence test for the pair
sum modulo three, or for the output level modulo nine, fails. -/
theorem integral {n P x y z : ℤ} {A B Z : ℚ[X]} {t : ℚ} (hn : n%9=3 ∨ n%9=6)
    (h : ∀ s : ℚ, (Z.eval s)^3+P*((A.eval s)^2-A.eval s*B.eval s+(B.eval s)^2)=n)
    (hz : Z.natDegree=4) (hs : (A+B).natDegree≤3)
    (ha : A.eval t=x) (hb : B.eval t=y) (hc : Z.eval t=z) :
    3 ∣ z ∧ ¬3 ∣ x+y-P ∧ ¬9 ∣ x^3+y^3+z^3-n := by
  have e := h t
  rw [ha,hb,hc] at e
  apply consequence hn (by exact_mod_cast e)
  by_cases hp : 3 ∣ P
  · exact Or.inl hp
  right
  by_contra he
  have hP : (P:ℚ)≠0 := by exact_mod_cast (show P≠0 from fun e₀ => hp (e₀ ▸ dvd_zero _))
  have hV : padicValRat 3 (P:ℚ)=0 := by
    rw [padicValRat.of_int,padicValInt.eq_zero_of_not_dvd hp];rfl
  have hE : Equation n P (-Z) (A+B) (A-B) := by
    intro s
    simp only [eval_add,eval_sub,eval_neg]
    linear_combination 4*h s
  have hv := obstruction hE (val_hard hn) hP hV (by rwa [natDegree_neg]) hs t
  rw [eval_add,ha,hb,←Int.cast_add] at hv
  apply hv (by exact_mod_cast (show x+y≠0 from fun e₀ => he (e₀ ▸ dvd_zero _)))
  rw [padicValRat.of_int,padicValInt.eq_zero_of_not_dvd he];rfl

#print axioms integral
end ThreeCubesResearch.QuarticTrace
