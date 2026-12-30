import Dec30PellGridPowers

/-! Recover a primitive integral point at every exponent without changing the original open condition. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

namespace Seed
variable (s : Seed n P)

theorem decode (k : ℕ) :
    ∃ A B C D : ℤ, Mixed n A B C D ∧ P A B C D ∧
      X n s.u s.v C = (s.walk k).1 ∧ Y s.v A B = (s.walk k).2 := by
  obtain ⟨q,⟨x,hx⟩,⟨y,hy⟩⟩ := s.orbit k
  let l := ell s.u s.v
  let m := n*s.K
  let A := s.a+m*(l*y-s.v*x)
  let B := s.b-m*(l*y+s.v*x)
  let C := s.c+2*s.v*m*x
  let D := s.d+2*s.u*m*x
  have mv : 0< s.v := s.pos
  have hl : 0< l := s.signs.1
  have X1 : X n s.u s.v C = (s.walk k).1 := by
    unfold C X
    unfold X modulus at hx
    unfold m
    linear_combination -hx
  have Y1 : Y s.v A B = (s.walk k).2 := by
    unfold A B Y m l
    unfold Y modulus at hy
    linear_combination -hy
  have e : A+B+C=n := by
    unfold A B C
    linear_combination s.start.row.level
  have h : s.v*D=s.u*C := by
    unfold C D
    linear_combination s.frame
  have row : Row n A B C D :=
    reverse mv.ne' hl.ne' h e (by rw [X1,Y1];exact q)
  have ha : m ∣ A-s.a := ⟨l*y-s.v*x,by unfold A;rw [add_sub_cancel_left]⟩
  have hb : m ∣ B-s.b := ⟨-(l*y+s.v*x),by unfold B;ring⟩
  have hc : m ∣ C-s.c := ⟨2*s.v*x,by unfold C;ring⟩
  have hd : m ∣ D-s.d := ⟨2*s.u*x,by unfold D;ring⟩
  have kn : s.K ∣ m := dvd_mul_left _ _
  have nn : n ∣ m := dvd_mul_right _ _
  obtain ⟨t,dn⟩ := s.stay _ _ _ _ (kn.trans ha) (kn.trans hb) (kn.trans hc) (kn.trans hd)
  have pr := s.start.pr.congr e (nn.trans ha) (nn.trans hb) (nn.trans hc)
  refine ⟨A,B,C,D,⟨row,pr,dn,?_⟩,t,X1,Y1⟩
  have cn := (row.nz dn).2.2
  apply neg_of_mul_neg_right _ mv.le
  rw [show s.v*(C*D)=C*(s.v*D) by ring,h,show C*(s.u*C)=s.u*C^2 by ring]
  exact mul_neg_of_neg_of_pos s.neg (by positivity)

#print axioms decode

end Seed

end ThreeCubesResearch.PellGrid
