import Dec30LBCrossing

/-! Moving one prime to the chosen scale preserves every other last matching exponent. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}


theorem indivisible.ne (z : indivisible W) : W ≠ 0 := by
  obtain ⟨T,e⟩ := z
  rintro rfl
  simp [dot] at e

theorem watch (f : Profile M P) (pa : 0 < factor D s r) (pr : r.Prime)
    (rm : r.Coprime M) (rn : r.Coprime N) (sp : 0 < s)
    (qp : 0 < q) (qm : q.Coprime M) (z : indivisible W)
    (w : along P q W) (wm : along P (q*s^N) W)
    (e : Edge P q (r*N) W) (sm : tight (factor D s r) q W) :
    ∃ Q : ℕ, ∃ X, q ∣ Q ∧ Watch P M s r N D Q X := by
  obtain ⟨k,l,t⟩ := crossing pr pa z.ne sm
  have hp := pr.pos
  have n : ((r^k:ℕ):ℤ) • W ≠ 0 := smul_ne_zero (by positivity) z.ne
  have o := e r pr (dvd_mul_right ..)
  refine ⟨q*r^k,_,dvd_mul_right ..,by positivity,qm.mul_left (rm.pow_left _),
    n,along.raise f w _ qp (pow_pos hp _),?_,?_,t,fun V => shortest f qp pr w z o,l⟩
  · rw [mul_right_comm q]
    exact along.raise f wm _ (Nat.mul_pos qp (pow_pos sp _)) (pow_pos hp _)
  · intro p pp pn g
    rw [mul_right_comm q] at g
    have cp := (rn.symm.of_dvd_left pn).pow_right k
    exact e p pp (dvd_mul_of_dvd_right pn r)
      (cancel f (along.descend f g (dvd_mul_right ..)
        (Nat.mul_pos (Nat.mul_pos qp pp.pos) (pow_pos hp _))) w qp pp.pos
        (by simpa [Int.isCoprime_iff_nat_coprime] using cp))

#print axioms watch

end
end ThreeCubesResearch.LB
