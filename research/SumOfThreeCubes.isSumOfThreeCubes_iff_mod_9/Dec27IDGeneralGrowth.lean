import Dec27IDGeneralMultiplier

/-! A lower bound for the absolute value of the multiplier in the affine family. -/
namespace ThreeCubesResearch.ID.Translate

variable {c a G B D r v K J s : ℤ}

theorem Seed.base_growth (f : Seed c a G B D r v K J s) (hs : 0≤ s) : s≤B := by
  have h : a≠0 := by have he := f.level_residue.1;omega
  have ha : 1≤a^2 := by have he := sq_pos_of_ne_zero h;omega
  have hb : B=1+64*a^2+8*(a*s)+32*(a*s)^2 := by
    apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
    have ht := f.minus
    rw [f.sign] at ht
    linear_combination f.plus + ht + f.level
  have hs' : s≤(a*s)^2 := by
    rw [mul_pow]
    exact (show s≤ s^2 by nlinarith).trans (le_mul_of_one_le_left (sq_nonneg _) ha)
  rw [hb]
  nlinarith [sq_nonneg (4*(a*s)+1)]

theorem Seed.growth (f : Seed c a G B D r v K J s) (hs : 0≤ s) (hu : 5*G≤ s) :
    s≤|K| := by
  have hb := f.base_growth hs
  have hG : 1≤G := by rw [f.level];nlinarith [sq_nonneg a]
  have hB : 1≤B := by omega
  have hp := f.plus
  have hD : 4*B≤5*(-D) := by omega
  let R := 2*B^2+B*D-D^2-D^3
  have hR : B^3≤2*R := by
    have hh := pow_le_pow_left₀ (by omega : 0≤4*B) hD 3
    have hr : R=G*(2*B-D)+(-D)^3 := by unfold R;rw [←hp];ring
    rw [hr]
    have hz : 0≤G*(2*B-D) := mul_nonneg (by omega) (by omega)
    nlinarith [pow_nonneg (by omega : 0≤B) 3]
  have ha : 1≤|a| := by
    have h : a≠0 := by have he := f.level_residue.1;omega
    have he := abs_pos.mpr h
    omega
  have hn : 8*|a|≤G+4*(14*a-1) := by
    rw [f.level]
    nlinarith [sq_abs a,neg_le_abs a,sq_nonneg (|a|-1)]
  have he : 8*|a| * B^3≤8*|a| * |K| := by
    calc
      _ ≤ (G+4*(14*a-1))*B^3 := by gcongr
      _ = G*B^3+4*(14*a-1)*B^3 := by ring
      _ ≤ G*(2*R)+4*(14*a-1)*B^3 := by gcongr
      _ = 8*a*K := by unfold R;linear_combination -2*f.toFrame.combo
      _ ≤ _ := by
        have hh := le_abs_self (8*a*K)
        rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<8)] at hh
        exact hh
  exact hb.trans ((le_self_pow₀ hB (by decide : 3≠0)).trans
    (le_of_mul_le_mul_left he (by positivity)))

#print axioms Seed.base_growth
#print axioms Seed.growth

end ThreeCubesResearch.ID.Translate
