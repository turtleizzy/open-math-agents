import Dec27CyDiff

/-! Linear determinant variation forces vanishing in all three quadratic coefficients. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

variable {r : ℝ} {n a b : ℤ} {A B C : Vec ℤ}

theorem combine (r : ℝ) (a b e f g i j k x y z : ℤ) :
    readout r a b e i x+readout r a b f j y-2*readout r a b g k z =
      readout r a b (e+f-2*g) (i+j-2*k) (x+y-2*z) := by
  unfold readout
  push_cast
  ring

theorem Affine.middle_zero (hn : ReciprocalPlane.Noncube n) (hr : r^3=n)
    (ha : a≠0) (hb : b≠0) {U V W : Vec ℤ}
    (hf : Affine (form r a b A B C) (form r a b U V W)) :
    (mixed n A B C U V W).s=0 ∧ (mixed n A B C U V W).t=0 ∧
      middle n a b A B C U V W=0 := by
  have h := hf.coeff.2
  rw [form_add,form_sub,standard hr,standard hr,standard hr,combine,defect_even] at h
  obtain ⟨p,q,e⟩ := read_zero hn hr ha hb h
  have u := congrArg Vec.s (prod_even n A B C U V W)
  have v := congrArg Vec.t (prod_even n A B C U V W)
  simp only [sc,add] at u v p q
  omega

#print axioms Affine.middle_zero

end
end ThreeCubesResearch.CycleMatrix
