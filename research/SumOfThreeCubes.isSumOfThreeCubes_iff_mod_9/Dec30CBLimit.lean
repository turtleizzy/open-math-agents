import Dec30CBQuartic
import Dec30NXTorSquare

/-! Algebraic constraints on the real branches at infinity. The cubic branch has no genuine quadratic value. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2500000

theorem disc {a b c : ℚ} (e : a*(a^2+3*b-3*c)+c=0) (f : 3*a^2+b-3*c=0) :
    4*b*(9*a^2-b)^2=27*c^2*(4*c-1) := by
  have r : 2*a*(a^2-b)=c := by linear_combination a*f-e
  linear_combination 4*((3*a^2+b)^2+(3*a^2+b)*3*c+9*c^2)*f-
    27*(2*a*(a^2-b)+c)*r

theorem cubic_coeff {a b c : ℚ} (dc : 0<1-4*c) (nc : c≠0)
    (i : a*(a^2+3*b^2*(1-4*c)-3*c)+c=0)
    (j : b*(3*a^2+b^2*(1-4*c)-3*c)=0) : b=0 := by
  by_contra h
  have d := disc (a:=a) (c:=c) (b:=b^2*(1-4*c)) (by linear_combination i) ((mul_eq_zero.mp j).resolve_left h)
  have pos : 0≤4*(b^2*(1-4*c))*(9*a^2-b^2*(1-4*c))^2 := by positivity
  have neg : 27*c^2*(4*c-1)<0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
  exact neg.not_ge (d ▸ pos)

theorem indep {s a b : ℚ} (sn : s≠0) {δ : ℝ} (h : δ^2=1-4*(s:ℝ)^3)
    (e : (a:ℝ)+b*δ=0) : a=0 ∧ b=0 := by
  by_cases i : b=0
  · rw [i] at e
    exact ⟨by exact_mod_cast (show (a:ℝ)=0 by simpa using e),i⟩
  have z : (b:ℝ)≠0 := by exact_mod_cast i
  have r : ((-a/b:ℚ):ℝ)=δ := by
    push_cast
    field_simp
    linear_combination -e
  rw [← r] at h
  have t : (-a/b)^2=1-4*s^3 := by exact_mod_cast h
  exact (nonsquare_rat sn t).elim

theorem affine_sum {s a b : ℚ} (sn : s≠0) {δ : ℝ} (h : δ^2=1-4*(s:ℝ)^3)
    (eq : quartic (-1) (δ^2) (-(s:ℝ)^3) (a+b*δ)=0) : b=0 := by
  rw [h,boundary] at eq
  have dc : 0<1-4*s^3 := by
    have p : 0≤1-4*(s:ℝ)^3 := by rw [← h];positivity
    have q : 0≤1-4*s^3 := by exact_mod_cast p
    exact lt_of_le_of_ne q (by simpa using (nonsquare_rat (y:=0) sn))
  rcases mul_eq_zero.mp eq with i|i
  · have u := (mul_eq_zero.mp i).resolve_left (by norm_num)
    have e : (s^3-1)*b=0 := by
      refine (indep (a:=s^3*a-3*s^3-a) sn h ?_).2
      push_cast
      linear_combination u
    exact (mul_eq_zero.mp e).resolve_left (by linarith)
  apply cubic_coeff (a:=a) (c:=s^3) dc (pow_ne_zero _ sn)
  all_goals
    have k : ((a*(a^2+3*b^2*(1-4*s^3)-3*s^3)+s^3:ℚ):ℝ)+
        ((b*(3*a^2+b^2*(1-4*s^3)-3*s^3):ℚ):ℝ)*δ=0 := by
      push_cast
      linear_combination -i-(3*(a:ℝ)*b^2+(b:ℝ)^3*δ)*h
    first | exact (indep sn h k).1 | exact (indep sn h k).2

#print axioms disc
#print axioms affine_sum

end ThreeCubesResearch.Bridge
