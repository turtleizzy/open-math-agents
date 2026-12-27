import Dec27CyMixed

/-! Recover three integer coefficients from the vanishing of a single complex number. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

def readout (r : ℝ) (a b e p q : ℤ) :=
  (e:ℂ)-(a:ℂ)*b*(weight*r*p+linear (-1) lower upper zeta*(r:ℂ)^2*q)

variable {r : ℝ} {n a b : ℤ} {A B C : Vec ℤ}

theorem read_zero (hn : ReciprocalPlane.Noncube n) (hr : r^3=n)
    (ha : a≠0) (hb : b≠0) {e p q : ℤ} (hz : readout r a b e p q=0) :
    p=0 ∧ q=0 ∧ e=0 := by
  have hrn : r≠0 := by
    rintro rfl
    exact hn 0 (by exact_mod_cast hr.symm)
  have im : (readout r a b e p q).im= -((a:ℝ)*b*weight.im*r)*(p-r*q) := by
    simp only [readout,Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.mul_re,
      Complex.intCast_im,Complex.intCast_re,Complex.ofReal_im,Complex.ofReal_re,
      pow_two,opposite]
    ring
  rw [hz,Complex.zero_im] at im
  have ha' : (a:ℝ)≠0 := by exact_mod_cast ha
  have hb' : (b:ℝ)≠0 := by exact_mod_cast hb
  have h : (p:ℝ)=r*q := sub_eq_zero.mp ((mul_eq_zero.mp im.symm).resolve_left
    (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero ha' hb') im_ne) hrn)))
  have m := congrArg (fun x : ℝ => x^3) h.symm
  change (r * _ : ℝ)^3 = _ at m
  rw [mul_pow,hr] at m
  have d := hn.homogeneous (show n*q^3=p^3 by exact_mod_cast m)
  have hp : p=0 := by simpa [d] using h
  exact ⟨hp,d,by simpa [readout,hp,d] using hz⟩

theorem standard (hr : r^3=n) (a b : ℤ) (A B C : Vec ℤ) :
    (form r a b A B C).det =
    readout r a b (defect n a b A B C) (triple n A B C).s (triple n A B C).t :=
  evaluation hr a b A B C

#print axioms read_zero

end
end ThreeCubesResearch.CycleMatrix
