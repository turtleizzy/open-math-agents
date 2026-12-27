import Dec26GridCubic

/-! A three-factor polynomial decomposition over the pure cubic order.
The base parameter and each numerator factor have degree six. -/

namespace ThreeCubesResearch.Dickson
open NormGrid

variable {R : Type*} [CommRing R]

def r (n l : R) := n^2*l^3
def P (n l : R) := 1+8*r n l
def L (n l : R) := 4*l*(r n l-1)
def h (n l : R) := n^2*L n l
def mid (n l t : R) := n^2*(L n l)^2*t^2-P n l
def top (n l t : R) := n*(t^2*(mid n l t)^2-L n l)

def u (n l : R) : Vec R := ⟨-n,2*n^2*l^2,2*n*l⟩
def left (n l t : R) : Vec R := ⟨mid n l t,0,-L n l⟩
def side (n l t : R) : Vec R :=
  ⟨h n l*t^2+(u n l).r*t,(u n l).s*t,1+(u n l).t*t⟩
def A (n l t : R) := N n (left n l t)
def B (n l t : R) := N n (side n l t)

theorem u_sq (n l : R) : mul n (u n l) (u n l) = ⟨n^2*P n l,0,h n l⟩ := by
  apply Vec.ext <;> simp only [mul,u,h,P,L,r] <;> ring

theorem side_product (n l t : R) :
    mul n (side n l t) (side n l (-t)) =
      ⟨n^2*t^2*mid n l t,n,h n l*t^2⟩ := by
  have H := u_sq n l
  have hr := congrArg Vec.r H
  have hs := congrArg Vec.s H
  have ht := congrArg Vec.t H
  simp only [mul] at hr hs ht
  apply Vec.ext <;> simp only [mul,side]
  · unfold mid h
    linear_combination -t^2*hr
  · linear_combination -t^2*hs
  · linear_combination -t^2*ht

theorem factor (n l t : R) :
    mul n (left n l t) (mul n (side n l t) (side n l (-t))) =
      ⟨n*top n l t,-n*P n l,0⟩ := by
  rw [side_product]
  apply Vec.ext <;> simp only [mul,left,top,mid,h] <;> ring

theorem three_norms (n l t : R) :
    A n l t * B n l t * B n l (-t) =
      (n*top n l t)^3-n*(n*P n l)^3 := by
  unfold A B
  rw [mul_assoc,← norm_mul,← norm_mul,factor]
  simp only [N]
  ring

theorem split {n l t S : R} (hs : P n l * S = top n l t) :
    A n l t * B n l t * B n l (-t) = (n*P n l)^3*(S^3-n) := by
  rw [three_norms,← hs]
  ring

theorem rootA {n l t z : R} (hz : z^3=n) (ht : h n l*t=ev z (u n l))
    (hn : IsUnit n) : A n l t = 0 := by
  have e : ev z (left n l t) = 0 := by
    have huv := eval_mul n z (u n l) (u n l)
    rw [u_sq,hz,sub_self,zero_mul,add_zero] at huv
    have hu := congrArg (fun v => v^2) ht
    simp only [ev] at huv hu ⊢
    apply (hn.pow 2).mul_left_cancel
    simp only [left,mid]
    unfold h at hu huv
    linear_combination hu - huv
  exact zero_dvd_iff.mp (divides_norm (m := (0:R)) (P := left n l t) (z := z)
    (by simp [hz]) (by simp [e]))

#print axioms split
#print axioms rootA

end ThreeCubesResearch.Dickson
