import Dec30LBGap

/-! A centered short ray plus a finite two-dimensional test forces two short vectors. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}

def expense (D s r : ℕ) := frameCost (factor D s r)

theorem paired (f : Profile M P) (h : Watch P M s r N D q W)
    (d : 0 < D) (a : 0 < factor D s r)
    (test : Input N M D s (expense D s r)) :
    ∃ Q : ℕ, q ∣ Q ∧ 0 < Q ∧ Q.Coprime M ∧ Two P D Q := by
  by_cases t : Two P D q
  · exact ⟨q,dvd_refl _,h.pos,h.good,t⟩
  have q0 := h.pos
  obtain ⟨U,V,u,v,ne,i,j⟩ := make_frame f q0 h.good a h.ne (h.gap test.sp t)
  have m := along.descend f (along.here P (q*N)) (dvd_mul_right ..) (Nat.mul_pos q0 test.pos)
  obtain ⟨l,x,y,z,e⟩ := coordinates f q0 h.good h.here u v m
  apply combine f h test u v i j e ne
  have w : sz W^3 ≤ (expense D s r : ℤ)*q^2 := by
    have small := h.short test.sp
    unfold tight at small
    have c : 0 < expense D s r := by unfold expense frameCost; positivity
    exact ((le_mul_of_one_le_left (pow_nonneg (sz_nonneg W) 3)
      (by omega : 1 ≤ (D:ℤ))).trans small.le).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by omega))
  have nz : l ≠ 0 := by intro z; exact ne (by rw [e.vol,z,mul_zero])
  exact test.clean _ (Int.natAbs_pos.mpr nz) (index_bound q0 e.vol w i j)

#print axioms paired

end
end ThreeCubesResearch.LB
