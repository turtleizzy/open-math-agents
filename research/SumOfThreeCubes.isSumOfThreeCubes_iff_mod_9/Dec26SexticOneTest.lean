import Dec26SexticReduced
import Dec26GUCovariant

/-! A single integrality condition for the three-cubes problem in the
binary cubic coordinates. Neither of the two covariant divisions uses
the size of the requested pair sum as a denominator. -/

namespace ThreeCubesResearch.SexticCubic

variable {n s r : ℤ} {A B d p q u : ℚ}

theorem one_test
    (hl : L n A B=(s:ℚ)*d^2) (hm : M n A B=((s:ℚ)*d)^3)
    (hf : F n A B p q=u^3) (hs : s≠0) (hd : d≠0) (hu : u≠0)
    (hj : j n A B s d p q=9*u^3*(r:ℚ)) (par : 2∣s+r) :
    ∃ x y z : ℤ, x+y= -s ∧ x^3+y^3+z^3=n := by
  have eq := triple hl hm hf (by exact_mod_cast hs) hd hu
  rw [hj,mul_div_cancel_left₀ _ (mul_ne_zero (by decide) (pow_ne_zero 3 hu))] at eq
  let Z := h n A B s d p q/(3*u^2)
  have e : 4*Z^3=((s^3+4*n+3*s*r^2:ℤ):ℚ) := by
    dsimp [Z]
    push_cast
    linear_combination eq
  obtain ⟨z,hz⟩ := GUCovariant.quarter_cube e
  rw [hz] at e
  have fin : 4*z^3=s^3+4*n+3*s*r^2 := by exact_mod_cast e
  exact GUCovariant.build (z:=z) (by omega) par

theorem hessian_test
    (hl : L n A B=(s:ℚ)*d^2) (hm : M n A B=((s:ℚ)*d)^3)
    (hf : F n A B p q=u^3) (sq : Squarefree (3*s)) (hd : d≠0) (hu : u≠0)
    {z : ℤ} (hz : h n A B s d p q=3*u^2*(z:ℚ)) :
    ∃ x y z : ℤ, x+y= -s ∧ x^3+y^3+z^3=n := by
  have hs := right_ne_zero_of_mul sq.ne_zero
  have eq := triple hl hm hf (by exact_mod_cast hs) hd hu
  rw [hz,mul_div_cancel_left₀ _ (mul_ne_zero (by decide) (pow_ne_zero 2 hu))] at eq
  let R := j n A B s d p q/(9*u^3)
  have e : ((3*s:ℤ):ℚ)*R^2=((4*z^3-s^3-4*n:ℤ):ℚ) := by
    dsimp [R]
    push_cast
    linear_combination -eq
  obtain ⟨r,hr⟩ := GUCovariant.squarefree_root sq e
  rw [hr] at e
  have er : 3*s*r^2=4*z^3-s^3-4*n := by exact_mod_cast e
  apply GUCovariant.build (z:=z) (r:=r) (by omega)
  have par : 2 ∣ s^2+3*r^2 := by
    apply sq.dvd_of_squarefree_of_mul_dvd_mul_left
    exact ⟨3*(z^3-n),by linear_combination 3*er⟩
  obtain ⟨a,ha⟩ := Int.two_dvd_mul_add_one s
  obtain ⟨b,hb⟩ := Int.two_dvd_mul_add_one r
  have aa : 2 ∣ s^2+s := ⟨a,by linear_combination ha⟩
  have bb : 2 ∣ r^2+r := ⟨b,by linear_combination hb⟩
  omega

#print axioms one_test
#print axioms hessian_test

end ThreeCubesResearch.SexticCubic
