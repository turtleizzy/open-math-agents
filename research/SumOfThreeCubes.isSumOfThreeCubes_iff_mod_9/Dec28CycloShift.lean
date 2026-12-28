import Dec28CycloBase

/-! Comparing the two signed factors with the pair sum. -/
namespace ThreeCubesResearch.CycloGap

variable {P D p r W : ℤ}

theorem shift_size (h : r*W=F P D p) (hd : D≠0) (hr : 0<r) (hp : 2*|P|≤|p|) :
    |p|^3≤2*r*|E P D p W| ∧ r*|E P D p W|≤(1+|D|^3)*|p|^3 := by
  have e := mul_F h
  have a : 2*|P|^3≤|p|^3 := by
    calc
      _ ≤ (2*|P|)^3 := by nlinarith only [show (0:ℤ)≤|P|^3 by positivity]
      _ ≤ _ := by gcongr
  have b : |p|^3≤|D|^3*|p|^3 :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (abs_pos.mpr hd : 1≤|D|))
  have u := abs_sub_le (P^3) 0 (D^3*p^3)
  have v := abs_sub_le (P^3) 0 (r*E P D p W)
  simp only [sub_zero,zero_sub,abs_neg] at u v
  rw [←e] at u
  rw [show P^3-r*E P D p W=D^3*p^3 by linear_combination -e] at v
  simp only [abs_mul,abs_pow,abs_of_pos hr] at u v
  constructor
  · linarith only [a,b,v]
  linarith only [u,a,show (0:ℤ)≤|P|^3 by positivity]

theorem shift_square (h : r*W=F P D p) (hd : D≠0) (hr : 0<r)
    (hp : 2*|P|≤|p|) (hg : 2*r≤|p|) : p^2≤|E P D p W| := by
  apply le_of_mul_le_mul_left _ (show 0<2*r by omega)
  refine le_trans ?_ (shift_size h hd hr hp).1
  rw [show |p|^3=|p| *p^2 by rw [show 3=1+2 by decide,pow_add,pow_one,sq_abs]]
  gcongr

#print axioms shift_size

end ThreeCubesResearch.CycloGap
