import Dec30NXQDisc

/-! Cubic reciprocity confines the second coefficient of every integer Pell unit to three residues. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual CubicJacobi CubicLocal CubicFrobenius QuadraticAlgebra

set_option maxHeartbeats 2000000

namespace Tangent

variable {h k x y z : ℤ}

theorem line_unit (h0 : ¬3∣h) (a : 3∣h+k) (z0 : ¬3∣z) :
    ¬3∣2*h^2*z ∧ ¬3∣2*h*(h+2*k)*z := by
  have t : ¬3∣h+2*k := by omega
  have g : ¬(3:ℤ)∣2 := by decide
  simp only [Int.prime_three.dvd_mul,not_or]
  exact ⟨⟨⟨g,fun u => h0 (Int.prime_three.dvd_of_dvd_pow u)⟩,z0⟩,
    ⟨⟨⟨g,h0⟩,t⟩,z0⟩⟩

theorem pell (h0 : ¬3∣h) (a : 3∣h+k) (e : x^2-disc h k*y^2=1) :
    9∣y ∨ (2*h^2*y)%9=1 ∨ (2*h^2*y)%9=8 := by
  have g := line_good e a
  by_cases b : 3∣y
  · left
    by_contra j
    obtain ⟨z,rfl⟩ := b
    obtain ⟨m,t⟩ := line_unit h0 a (z:=z) (by omega)
    have n : ¬9∣2*h^2*(3*z) := by
      rw [show 2*h^2*(3*z)=3*(2*h^2*z) by ring]
      omega
    have l := g.wild (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) n
    dsimp [line] at l
    rw [show 2*h*(h+2*k)*(3*z)=3*(2*h*(h+2*k)*z) by ring] at l
    omega
  exact .inr (g.unit_residue (line_unit h0 a b).2)

theorem pell_sign (h0 : ¬3∣h) (a : 3∣h+k) (e : x^2-disc h k*y^2=1)
    (b : ¬3∣y) : 9∣x-h^2*y ∨ 9∣x+h^2*y := by
  have v := (line_good e a).tame (line_unit h0 a b).2
  have g : 9∣h^3+k^3 := by
    rw [show h^3+k^3=(h+k)*(h^2-h*k+k^2) by ring]
    have d : 3∣h^2-h*k+k^2 := by
      rw [show h^2-h*k+k^2=(h+k)^2-3*(h*k) by ring]
      exact dvd_sub (dvd_pow a (by decide)) (dvd_mul_right _ _)
    exact mul_dvd_mul a d
  obtain ⟨r,i⟩ := v
  obtain ⟨s,j⟩ := g
  have o : 9∣x^2-(h^2*y)^2 := by
    unfold disc at e
    exact ⟨4*h*y^2*s-r,by linear_combination e-i+4*h*y^2*j⟩
  have z : ¬3∣h^2*y := fun q => (line_unit h0 a b).1
    (by rw [mul_assoc];exact dvd_mul_of_dvd_right q _)
  rw [sq_sub_sq,mul_comm] at o
  by_cases l : 3∣x+h^2*y
  · have t : ¬3∣x-h^2*y := by omega
    have c := (Int.prime_three.coprime_iff_not_dvd.mpr t).pow_left (m:=2)
    right
    exact c.dvd_of_dvd_mul_left o
  left
  exact ((Int.prime_three.coprime_iff_not_dvd.mpr l).pow_left (m:=2)).dvd_of_dvd_mul_right o

#check pell
#print axioms pell
#print axioms pell_sign
end Tangent

end ThreeCubesResearch.NX
