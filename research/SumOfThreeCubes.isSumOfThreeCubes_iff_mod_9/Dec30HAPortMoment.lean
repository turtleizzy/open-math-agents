import Dec30HALocal
import Dec30AxesKernel
import Dec29BlockCoefficient

/-! An explicit multiplier excludes simultaneous forward and reverse tangency at high powers of a pole prime. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open LC SumOfThreeCubes
variable {p M Q : ℕ} {X Y V W U : Vec} {l : Fin 3} {z t x y : ℤ}

def offset (D : ℤ) (A X : Vec) := A-D • X

def skew (A U : Vec) (l : Fin 3) (V : Vec) := A l^2*polar V U - U l^2*polar V A

theorem offset_contacts (eq : cube A=n*D^3) (top : (B:ℤ) ∣ cube U-n)
    (a : (B:ℤ) ∣ polar (offset D A U) A) (b : (B:ℤ) ∣ z*polar (offset D A U) U)
    (l : Fin 3) : (B:ℤ) ∣ z*Block.coeff A l*(offset D A U l)^5 := by
  let W := offset D A U
  have e : polar A W = D^2*polar W U+D^3*(cube U-n)+2*polar W A := by
    simp only [W,offset,polar,cube,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at eq ⊢
    linear_combination -eq
  have f : cube W = 3*D^2*polar W U+2*D^3*(cube U-n)+3*polar W A := by
    simp only [W,offset,polar,cube,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at eq ⊢
    linear_combination -2*eq
  refine Block.coordinate (dvd_mul_of_dvd_right a z) ?_ ?_ l
  · rw [e,mul_add,mul_add,mul_left_comm z (D^2)]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right b _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right top _) _))
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right a _) _)
  rw [f,mul_add,mul_add,mul_left_comm z (3*D^2)]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right b _)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right top _) _))
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right a _) _)

theorem skew_cancel (eq : cube A=n*D^3) (top : (B:ℤ) ∣ cube U-n)
    (a : (B:ℤ) ∣ polar (offset D A U) A) (u : IsCoprime (B:ℤ) (A l))
    (d : (B:ℤ) ∣ D^k)
    (b : (B:ℤ) ∣ z*skew A U l (offset D A U)) :
    (B:ℤ) ∣ z*Block.coeff A l := by
  have c : (B:ℤ) ∣ z*polar (offset D A U) U := by
    apply (u.pow_right (n:=2)).dvd_of_dvd_mul_left
    rw [show A l^2 * (z*polar (offset D A U) U) =
        z*skew A U l (offset D A U) + z*U l^2*polar (offset D A U) A by unfold skew;ring]
    exact dvd_add b (dvd_mul_of_dvd_right a _)
  have s : IsCoprime (B:ℤ) (offset D A U l) := by
    obtain ⟨s,t,uv⟩ := u
    have v : IsCoprime (B:ℤ) (1-t*D*U l) := by
      have y : (B:ℤ) ∣ (t*D*U l)^k := by
        rw [mul_pow,mul_pow]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _
      obtain ⟨w,f⟩ := y
      exact (show IsCoprime (B:ℤ) (1-(t*D*U l)^k) from
        ⟨w,1,by linear_combination -f⟩).of_isCoprime_of_dvd_right
          (one_sub_dvd_one_sub_pow _ _)
    obtain ⟨m,j,e⟩ := v
    change IsCoprime (B:ℤ) (A l-D*U l)
    exact ⟨m+j*s,j*t,by linear_combination e+j*uv⟩
  exact s.pow_right.dvd_of_dvd_mul_right (offset_contacts eq top a c l)

theorem coeff_ne (nc : ∀ z : ℤ, z^3 ≠ n) (dn : D ≠ 0) (e : cube A=n*D^3) (l : Fin 3) :
    Block.coeff A l ≠ 0 := by
  have ne (x : ℤ) : cube A-x^3 ≠ 0 := by
    intro h
    have m : D^3 ∣ x^3 := by rw [←sub_eq_zero.mp h,e];exact dvd_mul_left _ _
    obtain ⟨b,rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (3:ℕ)≠0)).mp m
    apply nc b
    apply mul_left_cancel₀ (pow_ne_zero 3 dn)
    linear_combination e-h
  exact mul_ne_zero (mul_ne_zero (by simpa using ne 0) (ne _)) (ne _)

#print axioms skew_cancel
#print axioms coeff_ne

end
end ThreeCubesResearch.HA
