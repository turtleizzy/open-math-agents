import Mathlib

/-! The midpoint price at the first rational direction of a cubic change. -/
namespace ThreeCubesResearch.IX.Cone

/-- D is the logarithm of the coprime denominator and r is the
excess in the absolute value of the rational slope. -/
theorem rational_price {a h D r w T z z' c J M μ : ℝ}
    (ht : T = w+z-μ)
    (hs : (3/5)*(h+w-T+D) ≤ h/2+D+r)
    (hv : z' = z+(a+1)*w+J-c-M)
    (hh : z'+D+r < (h+2*w)/4) :
    (a+1/2)*w+J-c-M < 3/2*r+1/2*z-3/2*μ := by linarith

/-- Multiplying the first gap estimate by three pays for the
width of the first midpoint reduction. -/
theorem paid {a l e w H y d₁ i o g c A B M z J r μ : ℝ}
    (ha : a = e+l)
    (hz : z = M+c+e*y-(l+1)*w-d₁)
    (hm : M < A+d₁+(o+g+1)*w)
    (hA : A = (a+1/2)*w-c-e*H)
    (hJ : g*w ≤ J)
    (hμ : (o+i)*w ≤ μ)
    (hs : (a+1/2)*w+J-c-M < 3/2*r+1/2*z-3/2*μ)
    (hp : J+r < B+e*(H-w-y)) :
    (2*e-5/2+3*i)*w+2*J-2*d₁+2*e*y < 3*B := by
  rw [ha] at hs hA
  linarith

theorem reduced {e L w i j d₁ J y B : ℝ}
    (he : 0 ≤ e) (hy : 0 ≤ y) (hw : 0 < w)
    (h₁ : (L-1)*w ≤ J) (h₂ : d₁ ≤ j*w)
    (hb : B < L*w)
    (hp : (2*e-5/2+3*i)*w+2*J-2*d₁+2*e*y < 3*B) :
    2*e - 9/2+3*i-2*j < L := by
  apply (mul_lt_mul_iff_left₀ hw).mp
  have h0 := mul_nonneg he hy
  linarith

/-- The only surviving integer case has e=4 and l=2.
The second height would then require a gap more than twice
the first. -/
theorem finish {e l m i j L R : ℕ} {v w H B : ℝ}
    (he : 4 ≤ e) (hl : l+2 ≤ e) (hm : l+m=e)
    (hL : L ≤ l) (hR : R ≤ m)
    (ht : i+j=1)
    (hp : 2*(e:ℝ)-9/2+3*i-2*j < L)
    (hv : 0 < v) (hv' : v ≤ H) (hq : H < 2*w)
    (hu : ((L:ℝ)-1)*w < B)
    (hb : B ≤ ((R:ℝ)+1/2-2*j)*v) :
    False := by
  have h : 4*e + 6*i < 2*L + 9 + 4*j := by
    exact_mod_cast (show 4*(e:ℝ) + 6*(i:ℝ) < 2*(L:ℝ) + 9 + 4*(j:ℝ) by linarith)
  have hℓ : L=2 := by omega
  have hj : j=1 := by omega
  have hr : R ≤ 2 := by omega
  have hr' : (R:ℝ) ≤ 2 := by exact_mod_cast hr
  rw [hℓ] at hu
  rw [hj] at hb
  norm_num at hu hb
  have h0 := mul_le_mul_of_nonneg_right hr' hv.le
  linarith

#print axioms rational_price
#print axioms paid
#print axioms reduced
#print axioms finish

end ThreeCubesResearch.IX.Cone
