import Dec29BlockMoments
import Dec29StrideCriterion

/-! The integer form of the moment identity, with a nonvanishing multiplier for every coordinate. -/
namespace ThreeCubesResearch.Block

open Stride XS

variable {a b c x y z l n D : ℤ} {M : ℕ} {U V : Vec}

theorem fifth_int (g : (M:ℤ) ∣ (l*(x*a^2+y*b^2+z*c^2):ℤ))
    (h : (M:ℤ) ∣ (l*(a*x^2+b*y^2+c*z^2):ℤ))
    (f : (M:ℤ) ∣ (l*(x^3+y^3+z^3):ℤ)) :
    (M:ℤ) ∣ (l*((a^3+b^3+c^3)*(c^3+a^3)*(a^3+b^3))*x^5:ℤ) := by
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd] at g h f ⊢
  push_cast at g h f ⊢
  exact fifth g h f

def coeff (U : Vec) (i : Fin 3) :=
  cube U * (cube U-U (i+1)^3) * (cube U-U (i+2)^3)

theorem coordinate (g : (M:ℤ) ∣ l * polar V U)
    (h : (M:ℤ) ∣ l * polar U V) (f : (M:ℤ) ∣ l * cube V) (i : Fin 3) :
    (M:ℤ) ∣ l * coeff U i * V i^5 := by
  let a := U i
  let b := U (i+1)
  let c := U (i+2)
  let x := V i
  let y := V (i+1)
  let z := V (i+2)
  have r (A B : Vec) (k : Fin 3) :
      polar A B = A k*B k^2+A (k+1)*B (k+1)^2+A (k+2)*B (k+2)^2 := by
    fin_cases k
    · rfl
    · change _ = A 1*B 1^2 + A 2*B 2^2 + A 0*B 0^2
      unfold polar;ring
    · change _ = A 2*B 2^2 + A 0*B 0^2 + A 1*B 1^2
      unfold polar;ring
  have s (A : Vec) : cube A=A i^3+A (i+1)^3+A (i+2)^3 := by
    have j := r A A i
    unfold polar at j
    unfold cube;linear_combination j
  rw [r V U i] at g
  rw [r U V i] at h
  rw [s V] at f
  have e : coeff U i=(a^3+b^3+c^3)*(c^3+a^3)*(a^3+b^3) := by
    unfold coeff a b c
    rw [s U]
    ring
  rw [e]
  exact fifth_int (a:=a) (b:=b) (c:=c) (x:=x) (y:=y) (z:=z) g h f

theorem coeff_ne (hn : ¬ Represented n) (d : D≠0) (on : cube U = n*D^3)
    (i : Fin 3) : coeff U i ≠ 0 := by
  have a : n≠0 := fun e => hn ⟨0,0,0,by simp [e]⟩
  have q (t : ℤ) : cube U - t^3 ≠0 := by
    intro e
    rw [on,sub_eq_zero] at e
    have f : D^3∣t^3 := e ▸ dvd_mul_left _ _
    obtain ⟨b,rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (3:ℕ)≠0)).mp f
    apply hn
    refine ⟨b,0,0,mul_left_cancel₀ (pow_ne_zero 3 d) ?_⟩
    linear_combination -e
  exact mul_ne_zero (mul_ne_zero (by rw [on];exact mul_ne_zero a (pow_ne_zero 3 d)) (q _)) (q _)

#print axioms coordinate
#print axioms coeff_ne

end ThreeCubesResearch.Block
