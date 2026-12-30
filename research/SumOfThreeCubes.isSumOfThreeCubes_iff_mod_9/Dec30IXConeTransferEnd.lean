import Mathlib

/-! The scalar comparison after exactly one cubic power is lost. -/
namespace ThreeCubesResearch.IX.ConeTransfer

theorem short {R n : ℕ} {e k w v H L A B t : ℝ}
    (hk : 3 ≤ k) (he : e = k+1) (hv : 0 < v)
    (hH : w ≤ H) (ht : v+t ≤ H) (ht' : 0 ≤ t)
    (hA : A ≤ (L-1/2)*w-k*(H-w))
    (hB : B ≤ ((R:ℝ)-1/2)*v-k*(H-v))
    (hn : ((R:ℝ)-3/2)*v+k*(H-v)-e*t < n*v)
    (ha : (n:ℝ)*v < A) :
    B < L*w := by
  have h1 := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hH)
  have h2 := mul_le_mul_of_nonneg_right hk (show 0 ≤ H-v by linarith)
  have h3 := mul_le_mul_of_nonneg_left ht (show 0 ≤ k by linarith)
  rw [he] at hn
  by_cases h : t ≤ v/2
  · have hi : R ≤ n+1 := by
      by_contra! hh
      have hi' : (n:ℝ)+2 ≤ R := by exact_mod_cast (show n+2 ≤ R by omega)
      have h4 := mul_le_mul_of_nonneg_right hi' hv.le
      linarith
    have hi' : (R:ℝ) ≤ n+1 := by exact_mod_cast hi
    have h4 := mul_le_mul_of_nonneg_right hi' hv.le
    linarith
  · linarith

theorem paid {a e l w H y o n c M A B z J r μ : ℝ}
    (ha : a=e+l)
    (hz : z = M+c+e*y-(l+1)*w-w)
    (hm : M < A+w+(o+n+1)*w)
    (hA : A = (a+1/2)*w-c-(e-1)*H)
    (hn : n*w ≤ J) (hμ : (o+1)*w ≤ μ)
    (hs : (a+1/2)*w+J-c-M-(w+y) < 3/2*r+1/2*z-3/2*μ)
    (hp : J+r < B+(e-1)*(H-w-y)) :
    (2*e-13/2)*w+2*J+(2*e-5)*y < 3*B := by
  rw [ha] at hs hA
  linarith

theorem finish {e l L : ℕ} {w y B J : ℝ}
    (hl : 1 ≤ l) (he : l+4 ≤ e) (hL : L ≤ l)
    (hw : 0 < w) (hy : 0 ≤ y)
    (hb : B < L*w)
    (hj : ((L:ℝ)-3/2)*w-y < J) (hj' : 0 ≤ J)
    (hp : (2*(e:ℝ)-13/2)*w+2*J+(2*(e:ℝ)-5)*y < 3*B) :
    False := by
  have he' : 5 ≤ (e:ℝ) := by exact_mod_cast (show 5 ≤ e by omega)
  have h0 := mul_le_mul_of_nonneg_right he' hy
  have h1 := mul_le_mul_of_nonneg_right he' hw.le
  have hh : 2*(e:ℝ) < L+19/2 := by
    apply (mul_lt_mul_iff_left₀ hw).mp
    linarith
  have hi : 4*e < 2*L+19 := by
    exact_mod_cast (show 4*(e:ℝ) < 2*(L:ℝ)+19 by linarith)
  have hle : L ≤ 1 := by omega
  have hle' : (L:ℝ) ≤ 1 := by exact_mod_cast hle
  have h2 := mul_le_mul_of_nonneg_right hle' hw.le
  linarith

#print axioms short
#print axioms paid
#print axioms finish

end ThreeCubesResearch.IX.ConeTransfer
