import Dec30QCSplSeed

/-! The quotient norm 625 forces an ordinary integer. -/
namespace ThreeCubesResearch.QC

namespace Spl

variable {a b c d r u v l q : ℤ}

theorem five_sq (x : ℤ) (h : 5 ∣ x^2) : 5 ∣ x :=
  (show Prime (5:ℤ) by norm_num).dvd_of_dvd_pow h

theorem peel (e : u^2+15*v^2=25*d) :
    ∃ x y, u=5*x ∧ v=5*y ∧ x^2+15*y^2=d := by
  obtain ⟨x,f⟩ := five_sq _ (show 5 ∣ u^2 from ⟨5*d-3*v^2,by linear_combination e⟩)
  rw [f] at e
  have a : 5 ∣ 3*v^2 := by
    refine ⟨d-x^2,?_⟩
    apply mul_left_cancel₀ (by decide : (5:ℤ) ≠ 0)
    linear_combination e
  have p : Prime (5:ℤ) := by norm_num
  obtain ⟨y,g⟩ := five_sq _ ((p.dvd_or_dvd a).resolve_left (by decide))
  rw [g] at e
  refine ⟨x,y,f,g,?_⟩
  apply mul_left_cancel₀ (by decide : (25:ℤ) ≠ 0)
  linear_combination e

theorem norm625 (h : norm u v=625) : v=0 ∧ (u=25 ∨ u= -25) := by
  have a := discrim_eq u v
  rw [h] at a
  obtain ⟨x,y,f,g,k⟩ := peel (u:=2*u+v) (v:=v) (d:=100) a.symm
  obtain ⟨p,q,_,l,e⟩ := peel (d:=4) k
  have m : q=0 := by
    have b := sq_nonneg p
    by_contra d
    have z : 1 ≤ q^2 := by have := sq_pos_of_ne_zero d; omega
    omega
  have z : v=0 := by omega
  rw [z] at a
  have n : (u-25)*(u+25)=0 := by nlinarith
  rcases mul_eq_zero.mp n with h|h <;> omega

#print axioms norm625

end Spl

end ThreeCubesResearch.QC
