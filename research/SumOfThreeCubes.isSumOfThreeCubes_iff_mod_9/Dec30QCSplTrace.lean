import Dec30QCSplCube
import Dec30QCSplSmall

/-! The trace gives the unique integer intercept of the split shift. -/
namespace ThreeCubesResearch.QC

namespace Spl

variable {a b c d r u v l q : ℤ}

theorem quotient_trace (s : Data l q c) {x y : ℤ} (e : norm x y=(5*l)^3)
    (d : l^3 ∣ U c q x y ∧ l^3 ∣ V c q x y) :
    2*x+y=25 ∨ 2*x+y= -25 := by
  obtain ⟨⟨u,f⟩,⟨v,g⟩⟩ := d
  obtain ⟨r,h⟩ := norm625 (quotient s e f g)
  have p : norm c q*(2*x+y)=(2*c+q)*U c q x y+(c-7*q)*V c q x y := by
    unfold norm U V
    ring
  rw [s.eq,s.tr,f,g,r,mul_zero,mul_zero,add_zero,←mul_assoc] at p
  have m := mul_left_cancel₀ (mul_ne_zero (by decide : (5:ℤ) ≠ 0) (pow_ne_zero 3 s.pos.ne')) p
  rwa [m]

theorem unique (h : norm a b=5*l) (e : 2*X a b+Y a b=25 ∨ 2*X a b+Y a b= -25) :
    l=2 := by
  have z := discrim_eq a b
  rw [h] at z
  have t : 5 ∣ (2*a+b)^2 := ⟨4*l-3*b^2,by linear_combination -z⟩
  obtain ⟨m,d⟩ := five_sq _ t
  have r : 2*X a b+Y a b=(2*a+b)*((2*a+b)^2-3*norm a b) := by
    unfold X Y norm
    ring
  rw [d,h] at r
  have g : m*(5*m^2-3*l)=1 ∨ m*(5*m^2-3*l)= -1 := by
    rcases e with e|e
    · left
      apply mul_left_cancel₀ (by decide : (25:ℤ) ≠ 0)
      linear_combination e-r
    · right
      apply mul_left_cancel₀ (by decide : (25:ℤ) ≠ 0)
      linear_combination e-r
  have dvd : m ∣ 1 := by
    rcases g with g|g
    · exact ⟨_,g.symm⟩
    · exact ⟨-(5*m^2-3*l),by linear_combination g⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one dvd) with rfl|rfl <;>
    norm_num at g <;> omega

theorem intercept (h : 4*l^3-3*q^2=5) : l=2 ∧ (q=3 ∨ q= -3) := by
  obtain ⟨c,s⟩ := data h
  obtain ⟨r,g⟩ := s.lift
  obtain ⟨a,b,f,d⟩ := g.short s
  have u := g.divide (g.cube d)
  have v := quotient_trace s (by rw [norm_cube,f]) u
  have m := unique f v
  refine ⟨m,?_⟩
  rw [m] at h
  have w : (q-3)*(q+3)=0 := by nlinarith
  rcases mul_eq_zero.mp w with k|k <;> omega

#print axioms quotient_trace
#print axioms unique
#print axioms intercept

end Spl

end ThreeCubesResearch.QC
