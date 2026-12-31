import Dec30VTMordell
import Dec30VTRecover
import Dec30CBTurnSeeds

/-! Neither integral binary-form chart used by the two Pell tests can lift globally. -/
namespace ThreeCubesResearch.VT.Curve

open Bridge.Turn

set_option maxHeartbeats 2200000

variable {w f g : ℤ} {h : w%9=4}

theorem unit_v (h : w%9=4) : IsCoprime (v w) (3*w) ∧ IsCoprime (v w) (w+1) := by
  have z : v w%3=1 := by
    unfold v
    rw [show w=3*(w/3)+1 by omega]
    ring_nf
    omega
  have t : IsCoprime (v w) 3 := ⟨1,-(v w/3),by omega⟩
  have u : IsCoprime (v w) w := ⟨1,1-w,by unfold v;ring⟩
  obtain ⟨a,b,e⟩ := t
  exact ⟨IsCoprime.mul_right ⟨a,b,e⟩ u,
    a+b,-b*(w-2),by unfold v at e ⊢;linear_combination e⟩

theorem unit_q (h : w%9=4) : IsCoprime (q w) (3*w) := by
  have z : q w%3=1 := by
    unfold q
    rw [show w=3*(w/3)+1 by omega]
    ring_nf
    omega
  have t : IsCoprime (q w) 3 := ⟨1,-(q w/3),by omega⟩
  exact t.mul_right ⟨1,4+8*w,by unfold q;ring⟩

theorem first_curve (h : w%9=4)
    (e : (w+1)^2*f*g+v w*w^3*f^2+ -(w+1)*v w^2*g^2=3*w) :
    ¬ Cube (-(w+1)*v w^2*g^2) := by
  obtain ⟨b,c⟩ := unit_v h
  obtain ⟨i,j,t⟩ := b
  have r : IsCoprime (v w) g :=
    ⟨i+j*w^3*f^2,j*((w+1)^2*f+ -(w+1)*v w^2*g),by linear_combination t+j*e⟩
  rintro ⟨z,a⟩
  have u : IsCoprime (v w^2) (-(w+1)*g^2) :=
    (c.neg_right.mul_right r.pow_right).pow_left
  obtain ⟨l,k⟩ := Int.eq_pow_of_mul_eq_pow_odd u (by decide : Odd 3)
    (show v w^2*(-(w+1)*g^2)=z^3 by linear_combination a) |>.1
  obtain ⟨s,d⟩ := exact_root (x:=v w) (y:=v w) (z:=l^2)
    (by linear_combination (v w^2+l^3)*k) (by
      unfold v;nlinarith [sq_nonneg (2*w-1)])
  have j := congrArg (Int.cast (R:=ZMod 9)) d
  unfold v at j
  push_cast at j
  rw [at_four h] at j
  exact (show ∀ t : ZMod 9, 4^2-4+1≠t^3 by decide) s j

theorem second_curve (h : w%9=4)
    (e : 64*w^3*(w+1)^2*f*g+ -(w+1)*q w^2*f^2+q w*g^2=3*w) :
    ¬ Cube (q w*g^2) := by
  obtain ⟨i,j,t⟩ := unit_q h
  have r : IsCoprime (q w) g :=
    ⟨i+j*(-(w+1))*q w*f^2,j*(64*w^3*(w+1)^2*f+q w*g),
      by linear_combination t+j*e⟩
  rintro ⟨z,a⟩
  obtain ⟨l,k⟩ := (Int.eq_pow_of_mul_eq_pow_odd r.pow_right (by decide : Odd 3) a).1
  have := RootThree.quadratic k
  omega

theorem fixed (e : (first h).Sol) (i : (second h).Sol) :
    ¬ Cube ((first h).right e) ∧ ¬ Cube ((second h).right i) :=
  ⟨first_curve h ((first h).orbit e).level,second_curve h ((second h).orbit i).level⟩

#print axioms first_curve
#print axioms second_curve
#print axioms fixed

end ThreeCubesResearch.VT.Curve
