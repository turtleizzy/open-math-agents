import Dec28TriLight

/-! Near the zero-sum direction the other norms are large and the error is small. -/
namespace ThreeCubesResearch.ThreeNorms

variable {X Z Y H d t w n a b c : ℤ}

structure Close (H d X Z t : ℤ) : Prop where
  pos : 0 < H
  large : 1 ≤ t
  near : 400*t^2*(X+Z)^2 ≤ H
  tiny : 400*t^2*d^2 ≤ H

theorem Close.flip (h : Close H d X Z t) : Close H d Z X t :=
  ⟨h.pos,h.large,by rw [add_comm Z];exact h.near,h.tiny⟩

theorem Close.lower (h : Close H d X Z t) (n : Q X Z = H) (Y : ℤ) :
    H ≤ 8*Q (-Z) Y := by
  have u := mul_le_mul_of_nonneg_right (show 16 ≤ 400*t^2 by nlinarith [h.large])
    (sq_nonneg (X+Z))
  have e := u.trans h.near
  unfold Q at n
  have j : H ≤ 6*Z^2 := by
    nlinarith only [n,e,sq_nonneg (3*(X+Z)+2*Z),sq_nonneg Z]
  nlinarith only [j,Q_lower (-Z) Y]

theorem Close.small (h : Close H d X Z t) (k : w^2 ≤ t^2) :
    100*(w*(d-X-Z))^2 ≤ H := by
  have e := mul_le_mul_of_nonneg_left (sq_nonneg (d+X+Z)) (sq_nonneg t)
  have g := mul_le_mul_of_nonneg_right k (sq_nonneg (d-X-Z))
  nlinarith only [e,h.tiny,h.near,g]

theorem Shares.flip (s : Shares n Y d H X Z a b c) :
    Shares n Y d H Z X a c b := by
  refine ⟨?_,s.pair.symm,s.common,by rw [add_comm Z];exact s.trace,s.right,s.left,?_⟩
  · rw [←s.norm];unfold Q;ring
  · have r := s.error
    unfold R at r ⊢
    linear_combination r

#print axioms Close.lower
#print axioms Close.small
#print axioms Shares.flip

end ThreeCubesResearch.ThreeNorms
