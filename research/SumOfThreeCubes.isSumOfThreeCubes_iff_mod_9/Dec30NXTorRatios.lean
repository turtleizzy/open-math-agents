import Dec30NXTorSupply

/-! Two negative coordinate ratios parametrize mixed-sign points rationally. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {n a b c d : ℤ}

theorem Mixed.swap (p : Mixed n a b c d) : Mixed n b a c d := by
  obtain ⟨i,j,k,h⟩ := p.pr
  exact ⟨⟨by linear_combination p.row.level,by linear_combination p.row.cube⟩,
    ⟨j,i,k,by linear_combination h⟩,p.dn,p.sign⟩

theorem Mixed.turn (p : Mixed n a b c d) (h : a*d<0) : Mixed n c b a d := by
  obtain ⟨i,j,k,e⟩ := p.pr
  exact ⟨⟨by linear_combination p.row.level,by linear_combination p.row.cube⟩,
    ⟨k,j,i,by linear_combination e⟩,p.dn,h⟩

theorem Mixed.brother (p : Mixed n a b c d) : a*d<0 ∨ b*d<0 := by
  by_contra! h
  have q := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h.1 h.2) p.sign.le
  have d0 := p.dn
  have e : (a*d*(b*d))*(c*d)=d^6 := by linear_combination d^3*p.row.cube
  rw [e] at q
  exact not_lt_of_ge q (by positivity)

def rat (d a : ℤ) : ℚ := (d:ℚ)/a
def recover (n : ℤ) (s r : ℚ) := (n:ℚ)*r/(s+r+s^2*r^2)

theorem rat_neg (h : a*d<0) : rat d a<0 := by
  unfold rat
  rcases mul_neg_iff.mp h with h|h
  · exact div_neg_of_neg_of_pos (by exact_mod_cast h.2) (by exact_mod_cast h.1)
  exact div_neg_of_pos_of_neg (by exact_mod_cast h.2) (by exact_mod_cast h.1)

theorem Mixed.coord (p : Mixed n a b c d) (hn : n≠0) :
    recover n (rat d c) (rat d a)=(c:ℚ) := by
  obtain ⟨an,_,cn⟩ := p.row.nz p.dn
  have dn := p.dn
  have cube : (a:ℚ)*b*c=(d:ℚ)^3 := by exact_mod_cast p.row.cube
  have level : (a:ℚ)+b+c=n := by exact_mod_cast p.row.level
  have e : (rat d c+rat d a+(rat d c)^2*(rat d a)^2)*c=(n:ℚ)*rat d a := by
    unfold rat
    field_simp
    linear_combination (a:ℚ)*c*level-cube
  have nz : rat d c+rat d a+(rat d c)^2*(rat d a)^2≠0 := by
    intro z
    rw [z,zero_mul] at e
    have f : (n:ℚ)*rat d a≠0 := by unfold rat;positivity
    exact f e.symm
  unfold recover
  apply (div_eq_iff nz).mpr
  exact e.symm.trans (mul_comm _ _)

#print axioms Mixed.brother
#print axioms Mixed.coord
end Toric

end ThreeCubesResearch.NX
