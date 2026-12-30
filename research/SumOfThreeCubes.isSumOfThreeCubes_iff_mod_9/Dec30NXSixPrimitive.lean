import Dec30NXSixLattice

/-! Primitive representation by the norm from a square root of six modulo the signed level. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Six

structure Pair (w x y : ℤ) : Prop where
  e : N x y=3*w
  p : IsCoprime x y

variable {w x y r : ℤ}

theorem primitive_norm (h : w%9=4) (v : w ∣ r^2-6) :
    ∃ x y, N x y=w ∧ IsCoprime x y := by
  obtain ⟨x,y,p⟩ := exists_min (show w≠0 by omega) r
  obtain ⟨i,j⟩ := p.det v
  have e : |N x y|=|w| :=
    Int.dvd_antisymm (abs_nonneg _) (abs_nonneg _) (by simpa using i)
      (by simpa using p.mem.norm v)
  refine ⟨x,y,?_,j⟩
  rcases abs_eq_abs.mp e with a|a
  · exact a
  have z : (w:ZMod 3)=1 := by
    rw [←Int.cast_one,ZMod.intCast_eq_intCast_iff']
    norm_num
    omega
  unfold N at a
  have f := congrArg (Int.cast (R:=ZMod 3)) a
  push_cast at f
  rw [z,show (6:ZMod 3)=0 by decide,zero_mul,sub_zero] at f
  exact False.elim ((show ∀ t : ZMod 3, t^2≠ -1 by decide) _ f)

theorem start (h : w%9=4) (v : w∣r^2-6) : ∃ x y, Pair w x y := by
  obtain ⟨x,y,e,p⟩ := primitive_norm h v
  unfold N at e
  have c : IsCoprime x 3 := by
    obtain ⟨l,t⟩ : 3∣x^2-1 := by omega
    exact ⟨x,-l,by linear_combination t⟩
  obtain ⟨a,b,j⟩ := c.mul_right p
  exact ⟨3*x+6*y,x+3*y,by unfold N;linear_combination 3*e,
    a-b,-2*a+3*b,by linear_combination j⟩

def X (x y : ℤ) := 5*x+12*y
def Y (x y : ℤ) := 2*x+5*y

theorem Pair.next (h : Pair w x y) : Pair w (X x y) (Y x y) := by
  obtain ⟨e,a,b,p⟩ := h
  unfold N at e
  exact ⟨by unfold N X Y;linear_combination e,
    5*a-2*b,-12*a+5*b,by unfold X Y;linear_combination p⟩

#print axioms primitive_norm
#print axioms start
#print axioms Pair.next
end Toric.Six

end ThreeCubesResearch.NX
