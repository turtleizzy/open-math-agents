import Dec30LBWatch

/-! Combining all the last matches before normalizing the first vector. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}


theorem tight.enlarge (h : tight A q W) (dp : 0 < d) : tight A (q*d) W := by
  have e : q ≤ q*d := Nat.le_mul_of_pos_right q dp
  exact lt_of_lt_of_le h (by exact_mod_cast Nat.pow_le_pow_left e 2)

theorem center (f : Profile M P) (pa : 0 < factor D s r) (pr : r.Prime)
    (rm : (r*N).Coprime M) (rn : r.Coprime N)
    (h : 0 < r*N) (sp : 0 < s) (sf : s.Coprime (r*N))
    (qp : 0 < q) (qm : q.Coprime M) (qr : q.Coprime (r*N))
    (z : indivisible W) (wm : along P (q*s^N) W)
    (e : ∀ p : ℕ, p.Prime → p ∣ r*N → ∃ j : ℕ, ¬ along P (p^j) W)
    (sm : tight (factor D s r) q W) :
    ∃ Q : ℕ, ∃ X, q ∣ Q ∧ Watch P M s r N D Q X := by
  obtain ⟨d,dp,⟨k,l⟩,i,j⟩ := endpoint f h e
  have m := (rm.pow_left k).of_dvd_left l
  have c := (qr.pow_right k).of_dvd_right l
  have t : along P (q*d*s^N) W := by
    rw [mul_right_comm q]
    exact along.combine f wm i (c.mul_left (((sf.pow_left N).pow_right k).of_dvd_right l))
      (Nat.mul_pos qp (pow_pos sp _)) dp
  have u : Edge P (q*d) (r*N) W := by
    intro p pp pn a
    rw [mul_assoc] at a
    exact j p pp pn (along.descend f a (dvd_mul_left ..) (Nat.mul_pos qp (Nat.mul_pos dp pp.pos)))
  obtain ⟨Q,X,v,b⟩ := watch f pa pr (rm.of_dvd_left (dvd_mul_right ..))
    rn sp (Nat.mul_pos qp dp) (qm.mul_left m) z (along.descend f t (dvd_mul_right ..) (by positivity))
    t u (sm.enlarge dp)
  exact ⟨Q,X,dvd_trans (dvd_mul_right ..) v,b⟩

#print axioms center

end
end ThreeCubesResearch.LB
