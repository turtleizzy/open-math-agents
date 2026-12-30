import Dec30QCFlagLinear
import Dec30QCFlagDiv
import Dec30QCFlagLevel

/-! An exact recovery test involving two divisors and one final scalar divisibility. -/
namespace ThreeCubesResearch.QC

namespace Flag
open EisensteinResidual QuadraticAlgebra

def qBound (n : ℤ) := 2239488 * n^2 * (6 * 72^3 * (8*|n|)^4)

structure Test (n : ℤ) (k : Key) (L e : ℤ) : Prop where
  bound : k.q.norm ≤ qBound n
  qt : ¬3 ∣ k.q.norm
  ct : ¬3 ∣ k.T
  ma : 3 ∣ k.M
  bb : ¬3 ∣ k.B
  ll : ¬3 ∣ L
  ee : ¬3 ∣ e
  pp : ¬3 ∣ k.P
  ww : ¬3 ∣ k.W
  first : 3*k.B*L= -k.H
  second : k.P*e=k.U+k.V-3*k.S*L
  level : k.T^3*n=k.level L e
  column : k.T^2 ∣ k.Y L e

theorem Test.divisors {n L e : ℤ} {k : Key} (h : Test n k L e) :
    k.H ≠ 0 ∧ k.T^2*k.W ≠ 0 ∧ 3*k.B ∣ k.H ∧ k.P ∣ k.T^2*k.W := by
  have hT : k.T ≠ 0 := by have := h.ct; omega
  have hB : k.B ≠ 0 := by have := h.bb; omega
  have hL : L ≠ 0 := by have := h.ll; omega
  have hW : k.W ≠ 0 := by have := h.ww; omega
  have he : k.H=3*k.B*(-L) := by linear_combination h.first
  exact ⟨by rw [he]; exact mul_ne_zero (mul_ne_zero (by decide) hB) (neg_ne_zero.mpr hL),
    mul_ne_zero (pow_ne_zero 2 hT) hW,⟨_,he⟩,⟨_,(k.second h.first h.second).symm⟩⟩

theorem Test.recovers {n L e : ℤ} {k : Key} (h : Test n k L e) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n ∧ e=y+z ∧
      k.T*x=L+k.A*e ∧ k.T^2*y=k.Y L e :=
  k.recover (by have := h.ct; omega) h.first h.second h.column h.level

namespace Key
variable {k : Key} {x y z L e : ℤ}

theorem constraints (ht : k.T ≠ 0)
    (hs : k.T*((2*k.R-k.S)*y+(2*k.S-k.R)*z-3*k.A*x)+
        e*(k.A^2-k.A*k.B+k.B^2)=0)
    (he : e=y+z) (hx : k.T*x=L+k.A*e)
    (hy : k.Y L e=k.T^2*y) (hz : k.Z L e=k.T^2*z) :
    3*k.B*L= -k.H ∧ k.P*e=k.U+k.V-3*k.S*L := by
  constructor
  · apply mul_left_cancel₀ ht
    unfold Y A at hy
    unfold Z A at hz
    unfold A at hs hx
    linear_combination k.T*hs+(2*k.R-k.S)*hy+(2*k.S-k.R)*hz-k.bilinear.1 -
      ((k.B-2*(-k.M-k.B))*e-3*L)*k.norm_RS + 3*(-k.M-k.B)*k.T*hx
  · linear_combination k.balance L e - hy - hz + k.T^2*he

end Key

#print axioms Test.divisors
#print axioms Test.recovers
#print axioms Key.constraints

end Flag

end ThreeCubesResearch.QC
