import Dec30NXHArg

/-! The two specializations give primitive points whose entries are cubes modulo every power of three times the level. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.High
open Degree42

def X (n l p f : ℤ) := (p*n)^3*(V (l*p*n)*f^2)
def Y (l g : ℤ) := l^3*g^2

variable {n l p f g : ℤ}

theorem Frame.row (h : Frame n l p f g) :
    Row n (X n l p f) (Y l g) (C (l*p*n) f g) (D (l*p*n) f g) := by
  constructor
  · have z := identity (l*p*n)
    rw [h.Fval,h.Gval] at z
    have u := h.lp
    have v := h.pp
    apply mul_left_cancel₀ (show 243*l*p≠0 by positivity)
    unfold X Y C
    linear_combination z-(l*p^4*n^3*V (l*p*n)*f^2-243*g^2)*h.degree
  unfold X Y C D
  ring

theorem Frame.primitive (h : Frame n l p f g) : Primitive (X n l p f) (Y l g) (C (l*p*n) f g) := by
  obtain ⟨j,hj⟩ := h.gn
  have c : IsCoprime g n := ⟨-1,-j,by linear_combination hj⟩
  have z : IsCoprime (Y l g) n := h.cl.pow_left.mul_left c.pow_left
  obtain ⟨i,k,hk⟩ := z
  exact ⟨k,i+k,k,by linear_combination hk+k*h.row.level⟩

theorem Frame.both (h : Frame n l p f g) :
    Local (3*n) (X n l p f) ∧ Local (3*n) (Y l g) ∧ Local (3*n) (C (l*p*n) f g) := by
  have m : 9 ∣ V (l*p*n)-1 := by
    obtain ⟨i,u⟩ := h.branch
    exact ⟨i*n*(l*p*n-1),by unfold V;linear_combination n*(l*p*n-1)*u⟩
  have q : n ∣ V (l*p*n)-1 := ⟨l*p*(l*p*n-1),by unfold V;ring⟩
  have v := (three m).crt (away q h.cp) h.cp
  have a := (three h.f9).crt (show Local n f by simpa using (away_cube h.fn h.cl h.cp).neg) h.cp
  have b := (three h.g9).crt (away h.gn h.cp) h.cp
  have r : Local (3*n) g := by simpa using b.neg
  refine ⟨?_,?_,?_⟩
  · unfold X
    rw [sq f]
    exact (v.mul (a.mul a)).scale _
  · unfold Y
    rw [sq g]
    exact (r.mul r).scale _
  rw [show C (l*p*n) f g=V (l*p*n)*V (l*p*n)*(f*(-g)) by unfold C;ring]
  exact (v.mul v).mul (a.mul b)

#print axioms Frame.row
#print axioms Frame.primitive
#print axioms Frame.both
end Toric.High

end ThreeCubesResearch.NX
