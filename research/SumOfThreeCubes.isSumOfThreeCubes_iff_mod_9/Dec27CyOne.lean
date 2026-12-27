import Dec27CyWeights

/-! The imaginary part forces both integral coefficients of the product at a noncube. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

def form (r : ℝ) (a b : ℤ) (A B C : Vec ℤ) : Mat :=
  row r zeta (-1) upper lower a b A B C

def wanted (r : ℝ) (a b : ℤ) := ((a:ℂ)*b)^2*weight*r

variable {r : ℝ} {n a b : ℤ} {A B C : Vec ℤ}

theorem evaluation (hr : r^3=n) (a b : ℤ) (A B C : Vec ℤ) :
    (form r a b A B C).det =
      ↑(defect n a b A B C)-(a:ℂ)*b*(weight*r*(triple n A B C).s+
        linear (-1) lower upper zeta*(r:ℂ)^2*(triple n A B C).t) := by
  exact determinant (by exact_mod_cast hr : (r:ℂ)^3=n) zeta_eq sums product a b A B C

theorem imaginary (hr : r^3=n) (a b : ℤ) (A B C : Vec ℤ) :
    ((form r a b A B C).det-wanted r a b).im =
    -((a:ℝ)*b*weight.im*r)*(((triple n A B C).s:ℝ)+a*b-r*(triple n A B C).t) := by
  rw [evaluation hr]
  unfold wanted
  simp only [Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.mul_re,
    Complex.intCast_im,Complex.intCast_re,Complex.ofReal_im,Complex.ofReal_re,
    pow_two,opposite]
  ring

theorem scaled_coeffs (hn : ReciprocalPlane.Noncube n) (hr : r^3=n)
    (ha : a≠0) (hb : b≠0)
    (hz : ((form r a b A B C).det-wanted r a b).im=0) :
    (triple n A B C).s= -(a*b) ∧ (triple n A B C).t=0 := by
  have hrn : r≠0 := by
    rintro rfl
    exact hn 0 (by exact_mod_cast hr.symm)
  rw [imaginary hr] at hz
  have hv := im_ne
  have ha' : (a:ℝ)≠0 := by exact_mod_cast ha
  have hb' : (b:ℝ)≠0 := by exact_mod_cast hb
  have h : ((triple n A B C).s:ℝ)+a*b = r*(triple n A B C).t :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
      (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero ha' hb') hv) hrn)))
  have m := congrArg (fun x : ℝ => x^3) h.symm
  change (r * _ : ℝ)^3 = _ at m
  rw [mul_pow,hr] at m
  have d := hn.homogeneous (show n*(triple n A B C).t^3=((triple n A B C).s+a*b)^3
    by exact_mod_cast m)
  rw [d,Int.cast_zero,mul_zero] at h
  exact ⟨eq_neg_of_add_eq_zero_left (by exact_mod_cast h),d⟩

#print axioms scaled_coeffs

end
end ThreeCubesResearch.CycleMatrix
