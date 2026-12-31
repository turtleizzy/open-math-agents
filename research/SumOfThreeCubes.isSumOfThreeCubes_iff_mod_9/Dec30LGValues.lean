import Dec30LGStraight

/-! Exact integer relations give increased precision at the chosen factor of a modulus. -/
namespace ThreeCubesResearch.LG

open Stride FX.Mesh DyadicCount
open scoped Classical
set_option maxHeartbeats 900000

noncomputable section

variable {n C K r : ℤ} {b q d t m s j k h Y L : ℕ}
  {U V W X Z : Vec} {T : ℕ → Vec}


open Finset
variable {N : Vec} {a c u v H B R : ℤ} {i : Fin 3}

variable {f g l z o J M D P : ℕ} {A E F G : Vec} {x y w : ℤ}

theorem scale_cost (r : 0 < m) (u : 0 < h)
    (e : |x| ≤ 200*(m:ℤ)*h) (v : |y| ≤ 200*(m:ℤ)) (l : |w| ≤ 200*(h:ℤ))
    (k : 600*m^3*h^2 < J) :
    |x| *(m:ℤ)^2+|y| *(↑(m*h:ℕ):ℤ)^2+|w*(m:ℤ)| *(↑(1:ℕ):ℤ)^2 < J := by
  rw [Nat.cast_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),Nat.cast_one,one_pow,mul_one]
  have p : (1:ℤ) ≤ m := by exact_mod_cast r
  have g : (1:ℤ) ≤ h := by exact_mod_cast u
  have a : (h:ℤ) ≤ (h:ℤ)^2 := by nlinarith
  have b : (m:ℤ) ≤ (m:ℤ)^3 := by simpa using pow_le_pow_right₀ p (by decide : 1 ≤ (3:ℕ))
  have t : 600*(m:ℤ)^3*h^2 < (J:ℤ) := by exact_mod_cast k
  linarith only [t,mul_le_mul_of_nonneg_right e (sq_nonneg (m:ℤ)),
    mul_le_mul_of_nonneg_right v (sq_nonneg ((m:ℤ)*h)),
    mul_le_mul_of_nonneg_right l (Int.natCast_nonneg m),
    mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (m:ℤ)^3),
    mul_le_mul a b (Int.natCast_nonneg _) (sq_nonneg _)]

theorem linked_values (s : Row n T) (p : 0 < b) (j : 0 < J)
    (a : Persist T b J m U) (c : Persist T b J (m*h) W) (d : Persist T b J 1 V)
    (e : x • U+y • W=w • ((m:ℤ) • V))
    (k : |x| *(m:ℤ)^2+|y| *(↑(m*h:ℕ):ℤ)^2+|w*(m:ℤ)| *(↑(1:ℕ):ℤ)^2 < J) :
    (m:ℤ) ∣ 3*w*(dot V (T b)-dot V (T (b*m))) := by
  rw [smul_smul] at e
  have r := scale_eq s p j a c d e k
  simp only [value,mul_one] at r
  have o := a.pos
  have v := c.pos
  have g : b*m ∣ b*(m*h) := Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)
  have u := s.compatible _ _ (mul_pos p o) (mul_pos p v) g
  have f := Seven.dot_diff (c.base.onLine.down s g (mul_pos p v)).2 u
    (s.precise _ (mul_pos p o)) ((pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr g) 2).trans
      (s.precise _ (mul_pos p v)))
  have z : (m:ℤ)^2 ∣ 3*(dot W (T (b*m))-dot W (T (b*(m*h)))) :=
    (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left m b)) 2).trans f
  have t := congrArg (fun B => dot B (T (b*m))) e
  change dot (x • U+y • W) _ = dot ((w*(m:ℤ)) • V) _ at t
  have t' : x*dot U (T (b*m))+y*dot W (T (b*m)) = w*m*dot V (T (b*m)) := by
    simp [dot] at t ⊢
    linear_combination t
  apply (mul_dvd_mul_iff_left (by positivity : (m:ℤ) ≠ 0)).mp
  rw [←sq,show (m:ℤ)*(3*w*(dot V (T b)-dot V (T (b*m)))) =
    (-y)*(3*(dot W (T (b*m))-dot W (T (b*(m*h))))) by linear_combination -r+3*t']
  exact dvd_mul_of_dvd_right z _

#print axioms linked_values

end
end ThreeCubesResearch.LG
