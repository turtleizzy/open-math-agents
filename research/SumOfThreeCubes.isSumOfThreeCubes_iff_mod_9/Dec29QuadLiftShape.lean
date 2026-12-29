import Dec29QuadLiftPair
import Dec29QuadLiftReduce
import Dec29QuadLiftRoot

/-! A rational tangent plane with a moving chord through its singular point. -/
namespace ThreeCubesResearch.QuadLift

open Stride Splice

def base (A : Vec) : Vec := ![A 1^2,-A 0^2,0]
def axis (n D : ℤ) (A : Vec) : Vec := A 0^2 • A - ![n*D^3,0,0]
def move (n D : ℤ) (A : Vec) (t : ℤ) : Vec := ![n*D^2+t*A 1^2,t*(-A 0^2),0]
def f (n D : ℤ) (A : Vec) (t : ℤ) := cube (move n D A t)-n*(A 0^2)^3
def w (n D : ℤ) (A : Vec) (t : ℤ) := -3*(polar A (move n D A t)-n*D*(A 0^2)^2)
def denom (n D : ℤ) (A : Vec) (t : ℤ) := f n D A t*D+w n D A t*A 0^2
def point (n D : ℤ) (A : Vec) (t : ℤ) := mix (f n D A t) (w n D A t) A (move n D A t)

structure Good (n D : ℤ) (A : Vec) : Prop where
  big : 1< D.natAbs
  level : cube A=n*D^3
  two : IsCoprime D 2
  three : IsCoprime D 3
  unit : IsCoprime D n
  units : ∀ i, IsCoprime D (A i)

variable {n D : ℤ} {A : Vec}

theorem Good.nz (h : Good n D A) (i : Fin 3) : A i≠0 := by
  intro e
  have z := Int.isCoprime_iff_nat_coprime.mp (h.units i)
  simp [Nat.Coprime,e] at z
  exact h.big.ne z.symm

theorem Good.pair (h : Good n D A) : Pair A (axis n D A) (base A) := by
  refine ⟨?_,?_,?_⟩
  · intro g
    have e := cross_coord g 1 2
    change (A 0^2*A 1-0)*0=(A 0^2*A 2-0)*(-A 0^2) at e
    rw [mul_zero,sub_zero] at e
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (h.nz 0)) (h.nz 2))
      (neg_ne_zero.mpr (pow_ne_zero 2 (h.nz 0))) e.symm
  · have c := h.level
    unfold cube at c
    change (A 0^2*A 0-n*D^3)*A 0^2+(A 0^2*A 1-0)*A 1^2+(A 0^2*A 2-0)*A 2^2=0
    linear_combination A 0^2*c
  · change A 1^2*A 0^2+(-A 0^2)*A 1^2+0*A 2^2=0
    ring

theorem tangent (n D : ℤ) (A : Vec) (t : ℤ) : polar (move n D A t) A=n*A 0^2*D^2 := by
  change (n*D^2+t*A 1^2)*A 0^2+t*(-A 0^2)*A 1^2+0*A 2^2=_
  ring

#print axioms Good.pair
#print axioms tangent

end ThreeCubesResearch.QuadLift
