import Mathlib

/-! Accumulating the cost of rational zeros at the two external directions. -/
namespace ThreeCubesResearch.IX.LossZeros

variable {i I J h l m c ω W d N b α k x C β B a z s₀ p j S : ℝ}

/-- Finite-degree comparison for any number k of the second external factors
in the first frame's quotient. -/
theorem external
    (hw : 0 ≤ W) (hi : 1 ≤ i) (hh : i+J ≤ h) (hl : l ≤ m)
    (hc : (2*i+ω)*W ≤ c)
    (hN : 2*m*W-d+(m-l)+h ≤ N)
    (hN' : N < (l+1/2)*W-c+(ω+1)*W+α)
    (hk : k+α < (m+1/2)*W-d+b-1/2) :
    k < b-1-J := by
  linarith only [hh,hi,hl,hc,hN,hN',hk,mul_le_mul_of_nonneg_right hi hw,
    mul_le_mul_of_nonneg_right hl hw]

theorem cost (hw : 2 ≤ W) (hx : 0 ≤ x) (hi : 0 ≤ i)
    (hB : B=(1+x)*W/2) (hI : I=i*W) (hb : b=(3+x)/2)
    (hc : 2*I ≤ c) (hh : i ≤ h)
    (hC : C ≤ d-x*W-c-h)
    (hβ : W-B/2+3*I/2+d/2-b/2 ≤ β) (hβ' : β ≤ i+2*C) :
    (W-1)/2+2*x+8*i ≤ d := by
  linarith only [hB,hI,hb,hc,hh,hC,hβ,hβ',hx,mul_le_mul_of_nonneg_left hw hx,
    mul_le_mul_of_nonneg_left hw hi]

theorem half
    (hW : W=2+z) (hx : 0 ≤ x) (hi : 0 ≤ i)
    (hd : (W-1)/2+2*x+8*i ≤ d) (hd' : 2*d ≤ 3*(1-z))
    (hp : p+j ≤ 1/4+9*z/4-d/2) (hj : 0 ≤ j)
    (hB : B=(1+x)*W/2) (hp' : p+j ≤ B-d+3*i/2) (hs : (3-i)/2-j ≤ s₀)
    (hjp : j ≤ p) :
    z ≤ 4/5 ∧ p < 1/2+z ∧ p+j*(1/2)^2 < (1-1/2)*(1/2+z+3*(1/2)/2) ∧
    15/8 ≤ (1+1/2)*s₀ := by
  have hw : W ≤ 3 := by linarith only [hd,hd',hW,hx,hi]
  have hp1 : p+j ≤ 1/2-13*i/2 := by
    linarith only [hB,hd,hp',mul_le_mul_of_nonneg_left hw hx,hx]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

/-- The archimedean bound and Sylvester bound together leave no room
for the half-interval slope gain. -/
theorem contradiction (hw : 2 ≤ W) (hw' : W ≤ 3) (hx : 0 ≤ x)
    (ha : a=(3-x)/2) (ha' : 9/7 ≤ a)
    (hd : (W-1)/2+2*x ≤ d)
    (hk : W*k ≤ 3*W/2+9/4-a*d)
    (hu : a ≤ k+3-W-S) (hs : 15/8 ≤ S) : False := by
  have hw0 : 0 ≤ W := by linarith only [hw]
  have hd0 : 0 ≤ d := by linarith only [hw,hd,hx]
  have hu1 := mul_le_mul_of_nonneg_left hu hw0
  rw [ha] at hu1
  linarith only [hu1,hk,hd,hx,hw,mul_le_mul_of_nonneg_right ha' hd0,
    mul_le_mul_of_nonneg_left hw hw0,mul_le_mul_of_nonneg_left hw' hx,
    mul_le_mul_of_nonneg_left hs hw0]

#print axioms external
#print axioms cost
#print axioms half
#print axioms contradiction

end ThreeCubesResearch.IX.LossZeros
