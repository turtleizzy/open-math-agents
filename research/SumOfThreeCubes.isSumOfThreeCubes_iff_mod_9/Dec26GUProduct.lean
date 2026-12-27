import Dec26GUTrace
import Mathlib.Data.Rat.Lemmas

/-! A product law over the rational Eisenstein algebra.
Two nontrivial cubic resolvents may cancel on the third intersection.
No coprimality conditions are needed. -/

namespace ThreeCubesResearch.Dec26GU

/-- For the monic intersection polynomial T³-(aT+b)(cT+d), the
product of the three values aT+b is exactly b³. -/
theorem line_product {R : Type*} [CommRing R] {a b c d x y z : R}
    (sum : x+y+z=a*c)
    (hx : (a*x+b)*(c*x+d)=x^3)
    (hy : (a*y+b)*(c*y+d)=y^3)
    (inj : ∀ u v : R, (x-y)*u=(x-y)*v → u=v) :
    (a*z+b)*(c*z+d)=z^3 ∧ (a*x+b)*(a*y+b)*(a*z+b)=b^3 := by
  have pair : a*d+b*c+x*y+x*z+y*z=0 := by
    apply inj
    linear_combination hx - hy + (x-y)*(x+y)*sum
  have ct : x*y*z=b*d := by
    linear_combination -hx - x^2*sum + x*pair
  constructor
  · linear_combination -ct - z^2*sum + z*pair
  · linear_combination a^3*ct + a^2*b*pair + a*b^2*sum

abbrev E := QuadraticAlgebra ℚ (-1) (-1)
abbrev C := algebraMap ℚ E

open QuadraticAlgebra

def line (a b : E) (t : ℚ) : E := a*C t+b

theorem rat_cancel {x : ℚ} (hx : x≠0) {u v : E} (h : C x*u=C x*v) : u=v := by
  have e : C x⁻¹*C x=1 := by rw [←map_mul,inv_mul_cancel₀ hx,map_one]
  rw [←one_mul u,←e,mul_assoc,h,←mul_assoc,e,one_mul]

theorem conjugate (a b : E) (x : ℚ) :
    star (line a b x)=line (star a) (star b) x := by
  have hc : star (C x)=C x := by ext <;> simp [C]
  unfold line
  rw [star_add,star_mul,hc,mul_comm]

theorem norm_product {a b : E} {x y z : ℚ}
    (sum : x+y+z=a.norm)
    (hx : (line a b x).norm=x^3) (hy : (line a b y).norm=y^3)
    (ne : x ≠ y) :
    (line a b z).norm=z^3 ∧ line a b x*line a b y*line a b z=b^3 := by
  have step (u : ℚ) (h : (line a b u).norm=u^3) :
      (a*C u+b)*(star a*C u+star b)=(C u)^3 := by
    change line a b u*line (star a) (star b) u=_
    rw [←conjugate,←algebraMap_norm_eq_mul_star,h,map_pow]
  have sm : C x+C y+C z = a*star a := by
    rw [←map_add,←map_add,sum,algebraMap_norm_eq_mul_star]
  obtain ⟨hz,mul⟩ := line_product sm (step _ hx) (step _ hy)
    (fun _ _ h => rat_cancel (sub_ne_zero.mpr ne) (by rw [map_sub]; exact h))
  refine ⟨?_,mul⟩
  have he : C (line a b z).norm = C (z^3) := by
    rw [algebraMap_norm_eq_mul_star,conjugate,map_pow]
    exact hz
  exact (algebraMap_inj (R:=ℚ) (a:=-1) (b:=-1)).mp he

/-- Opposite cubic classes in the rational Eisenstein algebra yield an
explicit cube root at the third intersection. -/
theorem cancel_resolvents {a b ℓ : E} {x y z : ℚ}
    (sum : x+y+z=a.norm)
    (hx : (line a b x).norm=x^3) (hy : (line a b y).norm=y^3)
    (ne : x ≠ y) (ny : y ≠ 0)
    (swap : line a b y=ℓ^3*star (line a b x)) :
    ∃ γ : E, γ^3=line a b z ∧ γ.norm=z := by
  obtain ⟨hz,mul⟩ := norm_product sum hx hy ne
  have scal : ℓ.norm*x=y := by
    apply (show Odd 3 by decide).pow_injective
    change (ℓ.norm*x)^3=y^3
    rw [swap,map_mul,map_pow,norm_star,hx] at hy
    rw [mul_pow,hy]
  have fact : star ℓ^3*b^3=C (y^3)*line a b z := by
    rw [←mul,swap]
    calc
      _ = (ℓ*star ℓ)^3*(line a b x*star (line a b x))*line a b z := by ring
      _ = _ := by
        rw [←algebraMap_norm_eq_mul_star,←algebraMap_norm_eq_mul_star,hx,
          ←map_pow,←map_mul,←mul_pow,scal]
  let γ := C y⁻¹ * star ℓ * b
  have cube : γ^3=line a b z := by
    dsimp [γ]
    rw [mul_pow,mul_pow,mul_assoc,fact,←mul_assoc,←map_pow,←map_mul,
      ←mul_pow,inv_mul_cancel₀ ny,one_pow,map_one,one_mul]
  refine ⟨γ,cube,?_⟩
  apply (show Odd 3 by decide).pow_injective
  change γ.norm^3=z^3
  rw [←map_pow,cube,hz]

/-- Integer coefficients in a monic depressed cubic force every
rational root to have denominator one. -/
theorem rat_root {s b : ℤ} {x : ℚ} (h : x^3=s*x+b) :
    ∃ a : ℤ, (a:ℚ)=x := by
  have he : x^3-b=s*x := by linear_combination h
  have div : x.den^3 ∣ x.den := by
    have t : ((s:ℚ)*x).den ∣ x.den := by
      simpa only [Rat.den_intCast,one_mul] using Rat.mul_den_dvd (s:ℚ) x
    rwa [←he,Rat.sub_intCast_den,Rat.den_pow] at t
  have d2 : x.den^2 ∣ 1 := by
    rw [pow_succ] at div
    exact (mul_dvd_mul_iff_right x.den_pos.ne').mp (by simpa using div)
  have small : x.den ∣ 1 := dvd_trans (dvd_pow_self _ (by decide : (2:ℕ)≠0)) d2
  exact ⟨x.num,Rat.coe_int_num_of_den_eq_one (Nat.eq_one_of_dvd_one small)⟩

#print axioms line_product
#print axioms cancel_resolvents
#print axioms rat_root

end ThreeCubesResearch.Dec26GU
