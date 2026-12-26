import Dec26GridCubic
import Mathlib.Algebra.Field.Basic

/-! A finite obstruction for varying the last column at fixed determinant.
The norm on the coefficients has no nontrivial zero when cubing is
injective and the characteristic is not three. -/
namespace ThreeCubesResearch.PrimitiveLift
open NormGrid

section
variable {F : Type*} [CommRing F]

def q (x y : F) : F := x^2-x*y+y^2
def dot (x y a b : F) : F := (2*a-b)*x+(2*b-a)*y

structure Data (n L z x y a b c d : F) : Prop where
  base : q x y+n*dot a b c d= -L*z
  first : dot x y a b+n*q c d=L
  second : dot x y c d+q a b=0

def obstruction (n L A δ : F) :=
  N n ⟨-4*L^2,-27*δ^2*n,27*A^2⟩

theorem eliminate {A S C δ L z : F} (g : 4*A*C-S^2=3*δ^2)
    (h : -2*z*A-z^2*S+z^3*C=L) (k : A=z*S+2*z^2*C) :
    3*z^2*S+3*z*A+2*L=0 ∧ 27*A^2*z^2-27*δ^2*z^4-4*L^2=0 := by
  have e : 3*z^2*S+3*z*A+2*L=0 := by linear_combination -2*h-z*k
  refine ⟨e,?_⟩
  linear_combination 9*z^4*g+18*z^2*A*k+(3*z*A+3*z^2*S-2*L)*e

theorem factor {n L z A δ : F} (he : z^3=n) (hz : 27*A^2*z^2-27*δ^2*z^4-4*L^2=0) :
    obstruction n L A δ = 0 := by
  apply zero_dvd_iff.mp
  refine divides_norm (z:=z) (by rw [he,sub_self]) ?_
  apply zero_dvd_iff.mpr
  simp only [ev]
  rw [←he]
  linear_combination hz

end

variable {F : Type*} [Field F] {n L z x y a b c d : F}

theorem anisotropic (hi : Function.Injective (fun t : F => t^3)) (h3 : (3:F)≠0)
    (h : q x y=0) : x=0 ∧ y=0 := by
  have he : x= -y := by
    apply hi
    dsimp
    unfold q at h
    linear_combination (x+y)*h
  have hy : y^2=0 := by
    apply mul_left_cancel₀ h3
    rw [he] at h
    unfold q at h
    linear_combination h
  have hz := sq_eq_zero_iff.mp hy
  exact ⟨by rw [he,hz,neg_zero],hz⟩

theorem bad (hi : Function.Injective (fun t : F => t^3)) (h3 : (3:F)≠0)
    (f : Data n L z x y a b c d) (he : z^3=n) :
    obstruction n L (q a b) (a*d-b*c)=0 ∧
    3*z^2*dot a b c d+3*z*q a b+2*L=0 := by
  obtain ⟨h0,h1,h2⟩ := f
  subst n
  have hf : q (x+z*a+z^2*c) (y+z*b+z^2*d)=0 := by
    unfold q dot at *
    linear_combination h0+z*h1+z^2*h2
  obtain ⟨hx,hy⟩ := anisotropic hi h3 hf
  have g : 4*q a b*q c d-dot a b c d^2=3*(a*d-b*c)^2 := by
    unfold q dot
    ring
  have h : -2*z*q a b-z^2*dot a b c d+z^3*q c d=L := by
    unfold q dot at h1 ⊢
    linear_combination h1-(2*a-b)*hx-(2*b-a)*hy
  have k : q a b=z*dot a b c d+2*z^2*q c d := by
    unfold q dot at h2 ⊢
    linear_combination h2-(2*c-d)*hx-(2*d-c)*hy
  have r := eliminate g h k
  exact ⟨factor rfl r.2,r.1⟩

#print axioms bad
end ThreeCubesResearch.PrimitiveLift
