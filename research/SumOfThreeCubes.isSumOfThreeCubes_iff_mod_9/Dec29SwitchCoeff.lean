import Dec29SwitchPrimitive

/-! The upper bound on each coefficient records the lower bound on the original multipliers. -/
namespace ThreeCubesResearch.Switch

namespace Bundle

variable {S T J V W R U B D C F : ℤ} (r : Bundle B S T J V W R U)

theorem linear_value (p : 0< D) (i : ℕ) (h : i≤10)
    (e : D*r.z i=r.d*r.g i*(C+F*r.j i)) : R*|C+F*r.j i|≤ D*W := by
  have a := (r.two i h).1
  have b := r.dp
  calc
    _ ≤ r.d*r.g i*|C+F*r.j i| := mul_le_mul_of_nonneg_right (r.low i h) (abs_nonneg _)
    _ = |r.d*r.g i*(C+F*r.j i)| := by rw [abs_mul,abs_of_pos (mul_pos b a)]
    _ = D*|r.z i| := by rw [←e,abs_mul,abs_of_pos p]
    _ ≤ _ := mul_le_mul_of_nonneg_left (r.three i h) p.le

theorem coefficients (p : 0< D) (rp : 0< R) (jp : 1≤ J)
    (e : ∀ i≤10, D*r.z i=r.d*r.g i*(C+F*r.j i)) :
    R*|C|≤2*J*D*W ∧ R*|F|≤2*J*D*W := by
  let z (i : ℕ) := R*(C+F*r.j i)
  have v (i : ℕ) (h : i≤10) : |z i|≤ D*W := by
    unfold z;rw [abs_mul,abs_of_pos rp];exact r.linear_value p i h (e i h)
  have a := v 0 (by decide)
  have b := v 1 (by decide)
  have l : 1≤ r.j 1-r.j 0 := by have := r.inc 0 1 (by decide) (by decide);omega
  have d (x : ℤ) : R*|x| ≤ |(r.j 1-r.j 0)*R*x| := by
    rw [abs_mul,abs_of_pos (show 0<(r.j 1-r.j 0)*R from mul_pos (by omega) rp)]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left rp.le l) (abs_nonneg _)
  have one : (r.j 1-r.j 0)*R*C=r.j 1*z 0-r.j 0*z 1 := by unfold z;ring
  have two : (r.j 1-r.j 0)*R*F=z 1-z 0 := by unfold z;ring
  have g (i : ℕ) (h : i≤10) : |r.j i|≤ J := by rw [abs_of_nonneg (r.jp i h)];exact r.one _ h
  constructor
  · apply (d C).trans
    rw [one]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul (r.j 0) (z 1)]
    linarith [mul_le_mul (g 1 (by decide)) a (abs_nonneg _) (by omega),
      mul_le_mul (g 0 (by decide)) b (abs_nonneg _) (by omega)]
  · apply (d F).trans
    rw [two]
    apply (abs_sub _ _).trans
    linarith [le_mul_of_one_le_left ((abs_nonneg _).trans a) jp]

#print axioms coefficients
end Bundle

end ThreeCubesResearch.Switch
