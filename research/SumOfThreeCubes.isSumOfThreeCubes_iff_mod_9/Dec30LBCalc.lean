import Dec30LBLine

/-! Changing the modulus and cancelling scalar factors. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}

theorem along.mul (h : along P q X) (a : ℤ) : along P q (a • X) := by
  intro i j
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sub]
  exact dvd_mul_of_dvd_right (h i j) _

theorem along.add (u : along P q X) (v : along P q Y) : along P q (X+Y) := by
  intro i j
  simp only [Pi.add_apply,add_mul,add_sub_add_comm]
  exact dvd_add (u i j) (v i j)

theorem along.sub (u : along P q X) (v : along P q Y) : along P q (X-Y) := by
  intro i j
  simp only [Pi.sub_apply,sub_mul,sub_sub_sub_comm]
  exact dvd_sub (u i j) (v i j)

theorem along.raise (f : Profile M P) (u : along P q X) (b : ℕ) (pq : 0 < q) (pb : 0 < b) :
    along P (q*b) ((b:ℤ) • X) := by
  have t := (near.change (X:=X) (f.coherent q (q*b) (dvd_mul_right ..) (by positivity))).mpr u
  intro i j
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sub,Nat.cast_mul]
  rw [mul_comm (q:ℤ)]
  exact mul_dvd_mul (dvd_refl _) (t i j)

theorem cancel (f : Profile M P) (h : along P (q*b) (a • X))
    (x : along P q X) (p : 0 < q) (pb : 0 < b) (e : IsCoprime (b:ℤ) a) : along P (q*b) X := by
  have t := (near.change (X:=X) (f.coherent q (q*b) (dvd_mul_right ..) (by positivity))).mpr x
  intro i j
  obtain ⟨k,l⟩ := t i j
  have w := h i j
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sub,Nat.cast_mul,l] at w
  rw [mul_left_comm] at w
  have g := e.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (by positivity : (q:ℤ) ≠ 0)).mp w)
  rw [l,Nat.cast_mul]
  exact mul_dvd_mul (dvd_refl _) g

theorem lowered (f : Profile M P) (h : along P (q*b) ((b:ℤ) • X)) (z : 0 < b) (pq : 0 < q) :
    along P q X := by
  apply (near.change (f.coherent q (q*b) (dvd_mul_right ..) (by positivity))).mp
  intro i j
  have w := h i j
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sub,Nat.cast_mul] at w
  rw [mul_comm (q:ℤ)] at w
  exact (mul_dvd_mul_iff_left (by positivity : (b:ℤ) ≠ 0)).mp w

#print axioms cancel
#print axioms lowered

end
end ThreeCubesResearch.LB
