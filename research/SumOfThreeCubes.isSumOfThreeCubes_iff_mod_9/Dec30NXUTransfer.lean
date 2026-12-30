import Dec30NXQSurface
import PairSumFibers

/-! A forbidden pair sum at the admissible levels 7u³+27u. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Tangent

def target (u : ℤ) := 7*u^3+27*u

def bad (u : ℤ) : Prop := ¬3∣u ∧ u%9≠1 ∧ u%9≠8
deriving Decidable

def F {R : Type} [CommRing R] (u b d : R) := u*((b+u)*b-1)-d^3

theorem transfer {R : Type} [CommRing R] (u b d : R) :
    (3*b+2*u)^3+(-3*b-u)^3+(-3*d)^3-(7*u^3+27*u)=27*F u b d := by
  unfold F
  ring

variable {u x y z : ℤ}

theorem allowed (h : ¬3∣u) : target u%9=2 ∨ target u%9=7 := by
  have v := DyadicNorm.cubic u
  unfold target
  omega

theorem reduce_three (h : ¬3∣u) (s : x+y=u) (e : x^3+y^3+z^3=target u) :
    ∃ b d : ℤ, x=3*b+2*u ∧ y= -3*b-u ∧ z= -3*d ∧ F u b d=0 := by
  have t := allowed h
  have u1 := DyadicNorm.cubic u
  have i := DyadicNorm.cubic x
  have j := DyadicNorm.cubic y
  have k := DyadicNorm.cubic z
  have p : 3∣x-2*u ∧ 3∣-z := by
    unfold target at e t
    omega
  obtain ⟨⟨b,f⟩,⟨d,g⟩⟩ := p
  have a : x=3*b+2*u := by omega
  have c : y= -3*b-u := by omega
  have m : z= -3*d := by omega
  refine ⟨_,_,a,c,m,?_⟩
  rw [a,c,m] at e
  have q := transfer u b d
  unfold target at e
  omega

theorem forbid (h : bad u) : ¬∃ x y z : ℤ, x^3+y^3+z^3=target u ∧ x+y=u := by
  rintro ⟨x,y,z,e,s⟩
  obtain ⟨b,d,_,_,_,t⟩ := reduce_three h.1 s e
  have j : ((b+u)-b)*((b+u)*b-1)=d^3 := by
    unfold F at t
    rw [add_sub_cancel_left]
    exact sub_eq_zero.mp t
  have r := unit j (by rw [add_sub_cancel_left];exact h.1)
  rw [add_sub_cancel_left] at r
  exact r.elim h.2.1 h.2.2

#print axioms transfer
#print axioms reduce_three
#check forbid
#print axioms forbid
end Tangent

end ThreeCubesResearch.NX
