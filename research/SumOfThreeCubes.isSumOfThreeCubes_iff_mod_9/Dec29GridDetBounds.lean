import Dec29GridDetMargin

/-! Size of the two complementary integral parameters. -/
namespace ThreeCubesResearch.GridDet

variable {j a u T W : ℤ}

theorem scalar_bounds (hj : 0 < |j|) (h : u*(15*a^2-6*a*u-u^2)=8*j) :
    |u|≤8*|j| ∧ |a|≤5*|j| := by
  let v := 15*a^2-6*a*u-u^2
  have hn : 8*j≠0 := mul_ne_zero (by decide) (abs_pos.mp hj)
  have h1 : |u|≤8*|j| := by
    simpa only [abs_mul,abs_of_pos (show (0:ℤ)<8 by decide)] using
      abs_dvd hn (show u∣8*j from ⟨v,h.symm⟩)
  have h2 : |v|≤8*|j| := by
    simpa only [abs_mul,abs_of_pos (show (0:ℤ)<8 by decide)] using
      abs_dvd hn (show v∣8*j from ⟨u,by rw [_root_.mul_comm v u];exact h.symm⟩)
  refine ⟨h1,?_⟩
  by_contra hh
  have ha : 5*|j| < |a| := lt_of_not_ge hh
  have h3 : |a| *|u| ≤ |a| *(8*|j|) := by gcongr
  have h4 : |u|^2≤(8*|j|)^2 := by gcongr
  have h5 : 5*|j| *|a| < |a| *|a| := by exact mul_lt_mul_of_pos_right ha (by linarith)
  have h6 : 5*|j| *|j| < |a| *|j| := by gcongr
  have h7 : |j| ≤ |j|^2 := by nlinarith
  have he := (le_abs_self v).trans h2
  have hi := le_abs_self (a*u)
  rw [abs_mul] at hi
  dsimp [v] at he
  nlinarith only [he,hi,h3,h4,h5,h6,h7,sq_abs a,sq_abs u]

theorem control (hj : 0 < |j|) (h : 8*a^3-T^2*W=8*j) (he : T+W=9*a) :
    |T|≤13*|j| ∧ |W|≤48*|j| := by
  have hs := scalar_bounds (a:=a) (u:=a-T) hj (by
    linear_combination h+T^2*he)
  obtain ⟨h1,h2⟩ := hs
  rw [abs_le] at h1 h2
  rw [abs_le,abs_le]
  omega

#print axioms scalar_bounds
#print axioms control

end ThreeCubesResearch.GridDet
