import Dec30LBEntry

/-! Keeping enough spare precision at the distinguished prime after the first scaling. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}


theorem reserve (e : Sparks M s P) (f : Profile M P)
    (sp : s.Prime) (sm : s.Coprime M) (ep : 0 < r) (es : r.Coprime s)
    (pa : 0 < A) (N k : ℕ) :
    ∃ q : ℕ, ∃ W, 0 < q ∧ q.Coprime (M*r) ∧ s^k ∣ q ∧
      indivisible W ∧ along P (q*s^N) W ∧ tight A q W := by
  have x := sp.pos
  obtain ⟨d,W,dp,dc,l,i,j,t⟩ := Sparks.initial e f sp sm ep es
    (show 0 < A*(s^N)^2 by positivity) (k+N)
  rw [pow_add] at l
  obtain ⟨b,lb⟩ := l
  let q := s^k*b
  have u : d = q*s^N := by dsimp [q];rw [lb,mul_right_comm]
  rw [u] at dp dc j t
  refine ⟨q,W,Nat.pos_of_mul_pos_right dp,dc.of_dvd_left (dvd_mul_right ..),
    dvd_mul_right ..,i,j,?_⟩
  unfold tight at *
  rw [Nat.cast_mul,Nat.cast_mul,mul_pow (q:ℤ),Nat.cast_pow (s^N) 2,mul_right_comm] at t
  exact lt_of_mul_lt_mul_right t (sq_nonneg _)

theorem prepared (e : Sparks M s P) (f : Profile M P)
    (sp : s.Prime) (sm : s.Coprime M) (a : active P s) (pa : 0 < factor D s r)
    (pr : r.Prime) (rn : r.Coprime N) (h : 0 < r*N)
    (rm : (r*N).Coprime M) (sf : s.Coprime (r*N)) (k : ℕ) :
    ∃ Q : ℕ, ∃ X, s^k ∣ Q ∧ Watch P M s r N D Q X := by
  obtain ⟨j,z⟩ := excludes_all f h rm sp.pos a
  obtain ⟨q,W,p,c,d,i,w,m⟩ := reserve e f sp sm h sf.symm pa N (max k j)
  obtain ⟨u,v⟩ := Nat.coprime_mul_iff_right.mp c
  have t : along P (s^j) W := along.descend f w
    (dvd_trans ((Nat.pow_dvd_pow _ (le_max_right k j)).trans d) (dvd_mul_right ..))
    (Nat.mul_pos p (pow_pos sp.pos _))
  obtain ⟨Q,X,l,b⟩ := center f pa pr rm rn h sp.pos sf p u v i w (z W i t) m
  exact ⟨Q,X,(Nat.pow_dvd_pow _ (le_max_left k j)).trans (d.trans l),b⟩

#print axioms prepared

end
end ThreeCubesResearch.LB
