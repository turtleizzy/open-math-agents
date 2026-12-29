import Dec26MAFourthInverse
import Mathlib.Data.Rat.Lemmas

/-! A successful single-twist incidence test and two integer coordinates
give a three-cubes representation of the prescribed level. -/
namespace ThreeCubesResearch.ReciprocalPlane.FourthPoint

section
variable {K : Type*} [CommRing K] {d a c R C A : K}

theorem output_identity (hc : R^3+C^3=d*c^3) (ha : R^3+A^3=d^2*a^3) (u v : K) :
    (R*(a*u*A+c*v*C))^3+(a*u*C^2+c*v*A^2)^3+(-(c^2*u*A+d*a^2*v*C))^3=
      R^3*H a c d^2*(u^3+d*v^3) := by
  unfold H
  linear_combination
    (3*a^2*c*u^2*v*A^2*C+a^3*(C^3+d*c^3-R^3)*u^3+(c^3*R^3-d^3*a^6)*v^3)*hc+
    (3*a*c^2*u*v^2*A*C^2+(a^3*R^3-c^6)*u^3+c^3*(A^3+d^2*a^3-R^3)*v^3)*ha

end

def lines (d a c u v R A C : ℚ) : Prop :=
  ∃ i j : ℤ, a*u*A+c*v*C=H a c d*i ∧ -(c^2*u*A+d*a^2*v*C)=H a c d*R*j

def oriented (d a c u v R A C : ℚ) : Prop :=
  if R^3+C^3=d*c^3 then lines d a c u v R A C else lines d a c u v (-R) (-C) (-A)

variable {d a c R C A u v x y : ℚ} {n : ℤ}

theorem output (hh : H a c d≠0) (hr : R≠0) (hu : u^3+d*v^3=n*H a c d)
    (hc : R^3+C^3=d*c^3) (ha : R^3+A^3=d^2*a^3)
    (hl : lines d a c u v R A C) : SumOfThreeCubes.IsSumOfThreeCubes n := by
  obtain ⟨i,j,hi,hj⟩ := hl
  let Y₀ := (a*u*C^2+c*v*A^2)/(H a c d*R)
  have h₀ : a*u*C^2+c*v*A^2=H a c d*R*Y₀ := by
    unfold Y₀
    rw [mul_comm (H a c d*R),div_mul_cancel₀ _ (mul_ne_zero hh hr)]
  have he := output_identity hc ha u v
  rw [hi,hj,h₀,hu] at he
  have heq : Y₀^3=((n-i^3-j^3:ℤ):ℚ) := by
    push_cast
    apply mul_left_cancel₀ (pow_ne_zero 3 (mul_ne_zero hh hr))
    linear_combination he
  have hd₀ : Y₀.den=1 := by
    apply Nat.pow_left_injective (by decide : (3:ℕ)≠0)
    change Y₀.den^3=(1:ℕ)^3
    rw [←Rat.den_pow,heq]
    simp only [Rat.den_intCast,one_pow]
  rw [←(Rat.den_eq_one_iff Y₀).mp hd₀] at heq
  have hy : Y₀.num^3=n-i^3-j^3 := by exact_mod_cast heq
  exact ⟨i,Y₀.num,j,by linear_combination -hy⟩

theorem sufficient (hd : d*H a c d≠0) (hm : d*a*c≠0)
    (hu : u^3+d*v^3=n*H a c d)
    (ht : A^3-C^3=d*H a c d) (he : x^3+y^3=d*H a c d)
    (hn : A*x+C*y≠0) (hi : incidence (d*H a c d) (d*a*c) A C x y)
    (hl : oriented d a c u v (d*a*c*(A*x+C*y)/(d*H a c d)) A C) :
    SumOfThreeCubes.IsSumOfThreeCubes n := by
  let T := d*a*c*(A*x+C*y)/(d*H a c d)
  have hr : T≠0 := div_ne_zero (mul_ne_zero hm hn) hd
  have hh : H a c d≠0 := (mul_ne_zero_iff.mp hd).2
  obtain ⟨hx,hy⟩ := (quadratic_iff hd ht).mp hi
  change oriented d a c u v T A C at hl
  unfold oriented at hl
  split at hl
  · rename_i hc
    apply output hh hr hu hc _ hl
    unfold H at ht
    linear_combination hc+ht
  · rename_i hc
    rcases two_branches hd ht he hx hy with h|h
    · exact False.elim (hc h.1)
    · exact output hh (neg_ne_zero.mpr hr) hu h.1 h.2 hl

#print axioms output_identity
#print axioms output
#print axioms sufficient
end ThreeCubesResearch.ReciprocalPlane.FourthPoint
