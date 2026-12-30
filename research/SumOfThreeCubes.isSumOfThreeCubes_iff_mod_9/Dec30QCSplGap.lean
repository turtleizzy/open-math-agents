import Dec30QCSplTrace
import Dec30QCSftShift

/-! An integral shift must equal three if it works at a nondegenerate zero of the shifted form. -/
namespace ThreeCubesResearch.QC

namespace Spl

variable {a b c d r u v l q : ℤ}

open Piv

variable {x y z s t : ℤ}

def Pair (l x y z : ℤ) : Prop :=
  ∃ u, form 1 (x+(l+1)*(y+z)) u (y+z-u)=form 0 x y z

theorem compare (l x y z u : ℤ) :
    form 0 x y z-form 1 (x+(l+1)*(y+z)) u (y+z-u)=
      (y+z)*(3*(x+l*(y+z))*(u-l*x)-((l^3-2)*(y+z)^2+3*y*z)) := by
  simp only [form,EisensteinResidual.norm_formula,FX.Unitary.beta]
  ring

theorem pair_iff : Pair l x y z ↔
    y+z=0 ∨ 3*(x+l*(y+z)) ∣ (l^3-2)*(y+z)^2+3*y*z := by
  constructor
  · rintro ⟨u,e⟩
    have d := compare l x y z u
    rw [e,sub_self,eq_comm,mul_eq_zero] at d
    exact d.imp_right fun h => ⟨u-l*x,(sub_eq_zero.mp h).symm⟩
  rintro (h|⟨v,e⟩)
  · exact ⟨0,(sub_eq_zero.mp (by rw [compare,h,zero_mul])).symm⟩
  refine ⟨v+l*x,?_⟩
  linear_combination -compare l x y z (v+l*x)+(y+z)*e

theorem ratio (hs : s ≠ 0) (h : (4*l^3-5)*s^2=3*t^2) :
    l=2 ∧ (t=3*s ∨ t= -3*s) := by
  obtain ⟨g,a,b,hg,hc,rfl,rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left t hs)
  have p : (4*l^3-5)*a^2=3*b^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (show (g:ℤ) ≠ 0 by exact_mod_cast hg.ne'))
    linear_combination h
  have u : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr hc
  have d : a^2 ∣ 3 := u.pow_left.pow_right.dvd_of_dvd_mul_right
    (show a^2 ∣ 3*b^2 from ⟨4*l^3-5,by linear_combination -p⟩)
  have w := Int.le_of_dvd (by decide : (0:ℤ)<3) d
  have m : a=1 ∨ a= -1 := by
    have ha := left_ne_zero_of_mul hs
    have v : -1 ≤ a := by by_contra! bad; nlinarith
    have v' : a ≤ 1 := by by_contra! bad; nlinarith
    omega
  have k := intercept (q:=b) (l:=l) (by rcases m with rfl|rfl <;> nlinarith)
  refine ⟨k.1,?_⟩
  rcases m with rfl|rfl <;> rcases k.2 with rfl|rfl <;> omega

theorem kernel (p : Pair l x y z) (hs : y+z ≠ 0) (h : x+l*(y+z)=0) :
    l=2 ∧ (x+y=0 ∨ x+z=0) := by
  have e := (pair_iff.mp p).resolve_left hs
  rw [h,mul_zero,zero_dvd_iff] at e
  obtain ⟨r,d⟩ := ratio (l:=l) (t:=y-z) hs (by linear_combination 4*e)
  subst l
  exact ⟨rfl,by omega⟩

#print axioms pair_iff
#print axioms ratio
#print axioms kernel

end Spl

end ThreeCubesResearch.QC
