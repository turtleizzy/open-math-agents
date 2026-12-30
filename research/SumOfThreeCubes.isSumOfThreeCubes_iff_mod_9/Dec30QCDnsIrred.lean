import Dec30QCDnsForm
import Mathlib.NumberTheory.FLT.Three

/-! The three rational flexes rule out every rational root at a nonintegral slope. -/
namespace ThreeCubesResearch.QC

namespace Dns

open CubicPath PrimeDenominatorForms CubicValueCRT Spl

variable {n i j h k u v w a b c d s t : ℤ} {p M : ℕ}

theorem flex {x y z : ℤ} (e : x^3+y^3+z^3=0) :
    (x=0 ∧ y+z=0) ∨ (y=0 ∧ x+z=0) ∨ (z=0 ∧ x+y=0) := by
  have r {a b : ℤ} (f : a^3+b^3=0) : a+b=0 := by
    have v : a= -b := (show Odd 3 from ⟨1,rfl⟩).pow_injective (by linear_combination f)
    omega
  by_cases x₀ : x=0
  · exact Or.inl ⟨x₀,r (by simpa [x₀] using e)⟩
  by_cases y₀ : y=0
  · exact Or.inr (Or.inl ⟨y₀,r (by simpa [y₀] using e)⟩)
  by_cases z₀ : z=0
  · exact Or.inr (Or.inr ⟨z₀,r (by simpa [z₀] using e)⟩)
  exact False.elim (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree
    x y (-z) x₀ y₀ (neg_ne_zero.mpr z₀) (by linear_combination e))

theorem no_root (q : IsCoprime i j) (hj : 1 < j) (e : F i j h s t=0) :
    s=0 ∧ t=0 := by
  have ji : ¬j ∣ i := by
    intro d
    have u := Int.isUnit_iff.mp (q.symm.isUnit_of_dvd d)
    omega
  have ia : i ≠ 0 := fun g => ji (by rw [g]; simp)
  have ib : i+j ≠ 0 := fun g => ji ⟨-1,by omega⟩
  have j₀ : j ≠ 0 := by omega
  let m := h*s+j*t
  have stop (r : m=0) (p : s=0) : s=0 ∧ t=0 := by
    unfold m at r
    rw [p,mul_zero,zero_add] at r
    exact ⟨p,(mul_eq_zero.mp r).resolve_left j₀⟩
  change (j*m-2*s)^3+((i-j)*m+2*s)^3+((j-i)*m-s)^3=0 at e
  rcases flex e with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · have z : s=0 := by linear_combination b
    have f : j*m=0 := by linear_combination a+2*z
    exact stop ((mul_eq_zero.mp f).resolve_left j₀) z
  · have z : (i+j)*m=0 := by linear_combination 3*a+2*b
    have f := (mul_eq_zero.mp z).resolve_left ib
    rw [f,mul_zero] at a
    exact stop f (by omega)
  have z : i*m=0 := by linear_combination b
  have f := (mul_eq_zero.mp z).resolve_left ia
  rw [f,mul_zero] at a
  exact stop f (by omega)

def Irred (i j h : ℤ) : Prop :=
  let f := poly i j h
  Irreducible (polynomial (f 0) (f 1) (f 2) (f 3))

theorem irred (q : IsCoprime i j) (hj : 1 < j) (h : ℤ) : Irred i j h := by
  have r (s t : ℤ) (e : value (poly i j h) s t=0) : s=0 ∧ t=0 :=
    no_root q hj ((val ..).symm.trans e)
  apply irred_of_nonzero
  · intro v
    have w := r 1 0 (by simpa [value,form] using v)
    exact one_ne_zero w.1
  exact fun s t ht e => ht (r s t e).2

#print axioms flex
#print axioms no_root
#print axioms irred

end Dns

end ThreeCubesResearch.QC
