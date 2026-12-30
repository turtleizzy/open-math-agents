import Dec29WildStopOuter

/-! The residual polynomial descent at integral weight and minimum minus two. -/
namespace ThreeCubesResearch.FX.WildTwo

open Polynomial
local notation "F" => ZMod 3
local notation "R" => (ZMod 3)[X]

variable {A B D E L P : R}

theorem coprime_congr (h : A ∣ D-E) (co : IsCoprime A E) :
    IsCoprime A D := by
  obtain ⟨K,hK⟩ := h
  rw [show D = E + K*A by linear_combination hK]
  exact co.add_mul_right_right K

theorem coprime_pow {n : ℕ} (h : A ∣ D^n) (co : IsCoprime D B) :
    IsCoprime A B := by
  exact (co.pow_left (m := n)).of_isCoprime_of_dvd_left h

theorem coprime_shift {n : ℕ}
    (h : A ∣ (D-E)^n) (co : IsCoprime A E) : IsCoprime A D := by
  obtain ⟨x,y,hxy⟩ := co
  have h1 : IsCoprime A (1+y*(D-E)) := by
    have : A ∣ (-(y*(D-E)))^n := by
      rw [neg_pow,mul_pow]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _
    have hco : IsCoprime (-(y*(D-E))) (1+y*(D-E)) :=
      ⟨1,1,by ring⟩
    exact coprime_pow this hco
  have h2 : IsCoprime A (y*D) := by
    apply coprime_congr _ h1
    exact ⟨-x,by linear_combination hxy⟩
  exact h2.of_mul_right_right

theorem cubic_forcing (ha : A.natDegree ≠ 0) (co : IsCoprime A D)
    (eq : A^3 ∣ E^3 - D*A^2) : derivative A = 0 := by
  have ne : A ≠ 0 := by intro h; simp [h] at ha
  obtain ⟨K,hK⟩ := eq
  have hd := congrArg derivative hK
  rw [derivative_sub,Wild.cube_derivative,derivative_mul,WildStop.square_derivative,
    derivative_mul,Wild.cube_derivative,zero_mul,zero_add] at hd
  have dv : A ∣ D * derivative A := by
    refine ⟨derivative D + A * derivative K,?_⟩
    apply mul_left_cancel₀ ne
    linear_combination hd
  have dv' := co.dvd_of_dvd_mul_left dv
  by_contra hx
  exact (natDegree_derivative_lt ha).not_ge (natDegree_le_of_dvd dv' hx)

theorem descent_diff (ha : A.natDegree ≠ 0) (co : IsCoprime A B)
    (hp : derivative P = 0)
    (eq : A^3 ∣ B^2 * (P+1)^3 + A^2 * (P-1)^2) :
    derivative A = 0 ∧ A ∣ derivative B := by
  have ne : A ≠ 0 := by intro h; simp [h] at ha
  have d : A^2 ∣ (P+1)^3 := by
    apply (co.pow_left.pow_right (n:=2)).dvd_of_dvd_mul_left
    exact (dvd_add_left (dvd_mul_right ..)).mp ((pow_dvd_pow A (by decide : 2 ≤ 3)).trans eq)
  have cop : IsCoprime A (P-1) := by
    have he : (P-1)-1 = P+1 := by
      have h : (3:R) = 0 := by exact_mod_cast (CharP.cast_eq_zero R 3)
      linear_combination -h
    apply coprime_shift (n:=3) _ isCoprime_one_right
    rw [he]
    exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans d
  obtain ⟨L,hL⟩ := d
  obtain ⟨K,hK⟩ := eq
  have e : A * K = B^2 * L + (P-1)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ne)
    rw [hL] at hK
    linear_combination -hK
  have copL : IsCoprime A L := by
    have c : IsCoprime A ((P-1)^2 - A*K) := by
      apply coprime_congr _ (cop.pow_right (n:=2))
      exact ⟨-K,by ring⟩
    rw [e,show (P-1)^2 - (B^2 * L + (P-1)^2) = (-B^2)*L by ring] at c
    exact c.of_mul_right_right
  have hd := congrArg derivative hK
  rw [derivative_add,derivative_mul,WildStop.square_derivative,Wild.cube_derivative,
      derivative_mul,WildStop.square_derivative,WildStop.square_derivative,
      derivative_sub,hp,derivative_one,derivative_mul,Wild.cube_derivative,hL] at hd
  have da : derivative A = 0 := by
    have dv : A ∣ (P-1)^2 * derivative A := by
      refine ⟨-B * derivative B * L - A * derivative K,?_⟩
      apply mul_left_cancel₀ ne
      linear_combination -hd
    have dv' := cop.pow_right.dvd_of_dvd_mul_left dv
    by_contra hx
    exact (natDegree_derivative_lt ha).not_ge (natDegree_le_of_dvd dv' hx)
  refine ⟨da,(co.mul_right copL).dvd_of_dvd_mul_left ?_⟩
  refine ⟨-derivative K,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 ne)
  rw [da] at hd
  linear_combination -hd

#print axioms cubic_forcing
#print axioms descent_diff
end ThreeCubesResearch.FX.WildTwo
