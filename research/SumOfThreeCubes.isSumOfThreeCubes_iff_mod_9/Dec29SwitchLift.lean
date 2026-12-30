import Dec29SwitchPrime

/-! Size and nonvanishing for the lifted vector of a marked direction. -/
namespace ThreeCubesResearch.Switch

open Stride FX.Mesh Seven RootBarrier Block

variable {n D m j t G L : ℤ} {A W : Vec} {B : ℕ}

def weight (A : Vec) : ℤ := sz (Grad A)+|coeff A 0|

theorem weight_nn (A : Vec) : 0≤ weight A :=
  add_nonneg (sz_nonneg _) (abs_nonneg _)

theorem short_lift {k : ℤ} (p : 0< G) (a : G*|m|≤ L) (b : G*|j|≤ L)
    (c : |k|≤ L) (A : Vec) :
    sz (RootBarrier.lift A G (coeff A 0*m) (coeff A 0*j) k)≤ weight A*L := by
  let C := coeff A 0
  have h : G*sz ![0,C*m,C*j]≤ |C| *L := by
    change G*max |(0:ℤ)| (max |C*m| |C*j|)≤ |C| *L
    rw [abs_zero,abs_mul,abs_mul]
    have := (abs_nonneg _).trans c
    rw [mul_max_of_nonneg _ _ p.le,mul_max_of_nonneg _ _ p.le,mul_zero]
    exact max_le (by positivity) (max_le
      (by linarith [mul_le_mul_of_nonneg_left a (abs_nonneg C)])
      (by linarith [mul_le_mul_of_nonneg_left b (abs_nonneg C)]))
  have v := add_sz (k • Grad A) (G • ![0,C*m,C*j])
  rw [sc_sz,sc_sz,abs_of_pos p] at v
  apply v.trans
  change _≤ (sz (Grad A)+|C|)*L
  linarith [mul_le_mul_of_nonneg_right c (sz_nonneg (Grad A))]

theorem marked_nonzero (h : Contact n D A W B) (p : 0< G) (nz : m≠0 ∨ j≠0)
    (e : (B:ℤ)∣coeff A 0*m-t*slope A W 1) (u : (B:ℤ)∣coeff A 0*j-t*slope A W 2)
    (a : G*|m|≤ L) (b : G*|j|≤ L) (s : |coeff A 0|^2*L<(B:ℤ)) :
    ¬(B:ℤ)∣G*t*A 0^2*polar (A-D • W) W := by
  intro bad
  have d := h.cut bad
  let C := coeff A 0
  have one (x y : ℤ) (f : (B:ℤ)∣C*x-t*y) (l : G*|x|≤ L) (z : x≠0) : False := by
    have v : (B:ℤ)∣C^2*(G*x) := by
      rw [show C^2*(G*x)=G*C*(C*x-t*y)+(G*t*C)*y by ring]
      exact dvd_add (dvd_mul_of_dvd_right f _) (dvd_mul_of_dvd_left d _)
    have k := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (pow_ne_zero 2 h.noncube)
      (mul_ne_zero p.ne' z))) ((dvd_abs _ _).mpr v)
    rw [abs_mul,abs_pow,abs_mul,abs_of_pos p] at k
    exact s.not_ge (k.trans (mul_le_mul_of_nonneg_left l (by positivity)))
  exact nz.elim (one _ _ e a) (one _ _ u b)

#print axioms short_lift
#print axioms marked_nonzero

end ThreeCubesResearch.Switch
