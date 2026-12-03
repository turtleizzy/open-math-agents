import TotalSumDenseMask

/-! The rounding step for the rectangular prime test and the signed pointwise
comparison needed for different upper and lower bandlimited functions. -/
namespace ThreeCubesResearch.TotalSumBandlimitedMask

theorem rounded (t : ℝ) : ∃ y : ℤ, |(y : ℝ)-t| ≤ 1/2 := by
  refine ⟨⌊t+1/2⌋, ?_⟩
  have h := Int.floor_le (t+1/2)
  have k := Int.lt_floor_add_one (t+1/2)
  rw [abs_le]
  constructor <;> linarith

theorem rectangle (B d x n : ℝ) (hB : 1≤B) (hd : B≤d ∧ d≤2*B)
    (hx : -(3*B)≤x ∧ x≤ -(2*B)) (hn : |n|≤B^3) :
    ∃ y : ℤ, |x^3+(y:ℝ)^3+(d-y)^3-n|≤24*B^2 := by
  have hB0 : 0<B := by linarith
  have hd0 : 0<d := by linarith [hd.1]
  have hx1 : (2*B)^3≤(-x)^3 := by gcongr <;> linarith [hx.1,hx.2]
  have hx2 : (-x)^3≤(3*B)^3 := by gcongr <;> linarith [hx.1,hx.2]
  have hd2 : d^3≤(2*B)^3 := by gcongr; exact hd.2
  have hBd : B^3≤d*B^2 := by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hd.1 (sq_nonneg B)]
  have hB3 : 0<B^3 := by positivity
  have h := abs_le.mp hn
  have hnum : 0≤4*(n-x^3)-d^3 := by nlinarith [h.1]
  have hup : 4*(n-x^3)-d^3≤3*d*(7*B)^2 := by
    nlinarith [h.2,pow_nonneg hd0.le 3]
  let q := Real.sqrt ((4*(n-x^3)-d^3)/(3*d))
  have hq0 : 0≤q := Real.sqrt_nonneg _
  have hd3 : 0<3*d := by positivity
  have hq : q^2=(4*(n-x^3)-d^3)/(3*d) := Real.sq_sqrt (div_nonneg hnum hd3.le)
  have hq2 := (eq_div_iff hd3.ne').mp hq
  have hq' : q^2≤(7*B)^2 := by rw [hq]; apply (div_le_iff₀ hd3).2; linarith [hup]
  have hqb : q≤7*B := by nlinarith
  obtain ⟨y,hy⟩ := rounded ((d+q)/2)
  let e := (y:ℝ)-(d+q)/2
  have he : |e|≤1/2 := hy
  have hid : x^3+(y:ℝ)^3+(d-y)^3-n=3*d*e*(q+e) := by dsimp [e]; nlinarith [hq2]
  refine ⟨y, ?_⟩
  rw [hid,abs_mul,abs_mul,abs_of_nonneg hd3.le]
  have hqe : |q+e|≤7*B+1/2 := by
    calc
      |q+e| ≤ |q|+|e| := abs_add_le _ _
      _ ≤ 7*B+1/2 := by rw [abs_of_nonneg hq0]; linarith
  calc
    3*d*|e| * |q+e| ≤ 3*(2*B)*(1/2)*(7*B+1/2) := by gcongr <;> first | positivity | exact hd.2 | exact he | exact hqe
    _ ≤ 24*B^2 := by nlinarith [mul_nonneg hB0.le (sub_nonneg.mpr hB)]

/-- An upper approximation for each rejected level may differ from the lower
approximation for the central level. This preserves the sign off the rectangle. -/
theorem minorant {I : Type*} [DecidableEq I] (J : Finset I)
    (g : I → ℝ) (c P Q : ℝ) (hc : 0≤c) (hg : ∀ j∈J,0≤g j) (hQ : 0≤Q)
    (outside_or_rejected : P≤0 ∨ (P≤Q ∧ ∃ j∈J, g j=c)) :
    c*P-(∑ j∈J,g j)*Q≤0 := by
  have hsum := Finset.sum_nonneg hg
  rcases outside_or_rejected with h | ⟨h,j,hj,he⟩
  · exact sub_nonpos.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos hc h) (mul_nonneg hsum hQ))
  · have hj' := Finset.single_le_sum hg hj
    rw [he] at hj'
    exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_left h hc).trans (mul_le_mul_of_nonneg_right hj' hQ))

/-- The only intercept where the linear factor from the pair sum can lose
its single zero is the cube intercept of the target. -/
theorem slice_at_cube {R : Type*} [CommRing R] (d k c : R) :
    3*d*(4*(c^3-(c+k*d)^3)-d^3) =
      -3*d^2*((4*k^3+1)*d^2+12*c*k^2*d+12*c^2*k) := by ring

theorem quadratic_discriminant {R : Type*} [CommRing R] (k c : R) :
    (12*c*k^2)^2-4*(4*k^3+1)*(12*c^2*k)= -48*c^2*k*(k^3+1) := by ring

end ThreeCubesResearch.TotalSumBandlimitedMask
#print axioms ThreeCubesResearch.TotalSumBandlimitedMask.rectangle
#print axioms ThreeCubesResearch.TotalSumBandlimitedMask.minorant

#print axioms ThreeCubesResearch.TotalSumBandlimitedMask.slice_at_cube
#print axioms ThreeCubesResearch.TotalSumBandlimitedMask.quadratic_discriminant
