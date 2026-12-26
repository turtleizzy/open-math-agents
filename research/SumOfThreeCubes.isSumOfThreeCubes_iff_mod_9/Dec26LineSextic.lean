import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-! The same monic sextic controls the parameter of the three rotations.
The unrotated choice forces an even target. -/

namespace ThreeCubesResearch.CubicLine
open Polynomial

theorem integral_parameter {z n M : ℤ} {d : ℚ}
    (h : (3*d^2*z-d^3-2*n)^2=(M:ℚ)*(n-d^3)) :
    ∃ D : ℤ, (D : ℚ) = d := by
  let f : ℤ[X] := X^6+(C (-6*z)*X^5+C (9*z^2)*X^4+C (4*n+M)*X^3+
    C (-12*n*z)*X^2+C (4*n^2-M*n))
  have hf : f.Monic := by
    unfold f
    apply monic_X_pow_add
    compute_degree!
  have hi : IsIntegral ℤ d := by
    refine ⟨f,hf,?_⟩
    simp only [f,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,algebraMap_int_eq,Int.coe_castRingHom]
    push_cast
    linear_combination h
  exact IsIntegrallyClosed.isIntegral_iff.mp hi

private theorem d_even {z n D : ℤ} {t : ℚ} (hn : ¬2 ∣ n)
    (ht : 3*t^2+4*((n:ℚ)-D^3)*z+D^4+8*n*D=0) : 2 ∣ D := by
  have hs : IsIntegral ℤ ((3*t)^2) := by
    rw [show (3*t)^2=((-12*(n-D^3)*z-3*D^4-24*n*D:ℤ):ℚ) by
      push_cast
      linear_combination 3*ht]
    exact isIntegral_algebraMap
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (K:=ℚ) (R:=ℤ) (by decide : 0<2) hs
  change (w:ℚ)=3*t at hw
  have e : w^2+12*(n-D^3)*z+3*D^4+24*n*D=0 := by
    suffices eq : (w:ℚ)^2+12*(n-D^3)*z+3*D^4+24*n*D=0 by exact_mod_cast eq
    rw [hw]
    linear_combination 3*ht
  by_contra hD
  have hP : 2 ∣ n-D^3 := by
    have h₁ : ∀ a b : ZMod 2, a≠0 → b≠0 → a-b^3=0 := by decide
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    rw [Int.cast_sub,Int.cast_pow]
    exact h₁ _ _ (mt (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mp hn)
      (mt (ZMod.intCast_zmod_eq_zero_iff_dvd D 2).mp hD)
  obtain ⟨v,hv⟩ := hP
  have hp : (8:ℤ) ∣ w^2+3*D^4 := by
    refine ⟨-3*(v*z+n*D),?_⟩
    rw [hv] at e
    linear_combination e
  have mod8 : (w:ZMod 8)^2+3*D^4=0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hp
  have test : ∀ a b : ZMod 8, a^2+3*b^4=0 → 4*b=0 := by decide
  have hd : (8:ℤ) ∣ 4*D := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
    (by push_cast; exact test _ _ mod8)
  omega

private theorem even_ds {n d z s : ℤ} (ho : ¬2 ∣ n) (hd₀ : 2 ∣ d)
    (h : (3*d^2*z-d^3-2*n)^2=s^3*(n-d^3)) :
    2 ∣ d ∧ 2 ∣ s := by
  have e : (3*(d:ZMod 2)^2*z-d^3-2*n)^2=(s:ZMod 2)^3*(n-d^3) := by
    simpa using congrArg (fun v : ℤ => (v : ZMod 2)) h
  have test : ∀ a b c j : ZMod 2, a ≠ 0 → b=0 →
      (3*b^2*c-b^3-2*a)^2=j^3*(a-b^3) → b=0 ∧ j=0 := by decide
  have hn : (n:ZMod 2) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mp ho
  obtain ⟨hd,hs⟩ := test _ _ _ _ hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd₀) e
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd d 2).mp hd,
    (ZMod.intCast_zmod_eq_zero_iff_dvd s 2).mp hs⟩

theorem even_target {z n s : ℤ} {d t : ℚ}
    (ht : 3*t^2+4*((n:ℚ)-d^3)*z+d^4+8*n*d=0)
    (h : (3*d^2*z-d^3-2*n)^2=(s:ℚ)^3*(n-d^3)) : 2 ∣ n := by
  obtain ⟨D,rfl⟩ := integral_parameter (z:=z) (n:=n) (M:=s^3) (by push_cast; exact h)
  have e : (3*D^2*z-D^3-2*n)^2=s^3*(n-D^3) := by exact_mod_cast h
  by_contra ho
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := even_ds ho (d_even ho ht) e
  rw [hu,hv] at e
  have g : (6*u^2*z-4*u^3-n)^2=2*v^3*(n-8*u^3) := by
    apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
    linear_combination e
  have a : (n:ZMod 2)^2=0 := by
    simpa [show (6 : ZMod 2)=0 by decide,show (4:ZMod 2)=0 by decide,
      show (2:ZMod 2)=0 by decide] using congrArg (fun t : ℤ => (t:ZMod 2)) g
  have test : ∀ b : ZMod 2, b^2=0 → b=0 := by decide
  exact ho ((ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mp (test _ a))

#print axioms integral_parameter
#print axioms even_target
end ThreeCubesResearch.CubicLine
