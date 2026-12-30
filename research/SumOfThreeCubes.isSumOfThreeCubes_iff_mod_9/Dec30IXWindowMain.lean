import Dec30IXConeSparse
import Dec30IXWindowArc
import Dec30IXWindowCost
import Dec30IXWindowScale

/-! A lower bound on the last intervening degree from a sparse polynomial. -/
namespace ThreeCubesResearch.IX.Window

open Polynomial
variable {K : Type*} [Field K] [CharZero K]

/-- A weighted leading polynomial has a support point in the window. -/
theorem support {P : K[X]} {x : K} {n r : ℕ}
    {I M D A β k : ℝ}
    (hx : x ≠ 0) (hp : P ≠ 0) (hf : (X-C x)^n ∣ P)
    (hd : P.natDegree=n+r) (hD : 0 < D)
    (h₁ : I-M < P.natDegree*D)
    (h₂ : k < P.natDegree)
    (h₃ : r*D ≤ I-A+β)
    (h₄ : ((r:ℝ)+1+k)*D ≤ I-A+β)
    (h₅ : ((r:ℝ)+1)*D ≤ M-A+β)
    (hz : ∀ j : ℕ, k < j → P.coeff j ≠ 0 →
      M+j*D ≤ I ∨ ∃ v : ℝ, min I (M+j*D) ≤ v+j*D ∧ v < A-β) :
    False := by
  have ht : max (I-M) (k*D) < (P.natDegree:ℝ)*D :=
    max_lt h₁ (mul_lt_mul_of_pos_right h₂ hD)
  have hi : ((r:ℝ)+1)*D ≤ I-A+β - max (I-M) (k*D) := by
    rcases le_total (I-M) (k*D) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  refine (not_lt_of_ge hi)
    (Cone.weighted_gap hx hp hf hd hD ht h₃ ?_)
  intro j h hj
  rcases max_lt_iff.mp h with ⟨hL,hk⟩
  by_contra hn
  rcases hz j ((mul_lt_mul_iff_left₀ hD).mp hk) hn with h0 | ⟨v,h0,hv⟩
  · linarith
  exact forbidden hL hj (Or.inr ⟨h0,hv⟩)

/-- Combining the degree budget with the weighted threshold.
All exponents are unscaled real numbers in this finite test. -/
theorem degree {P : K[X]} {x : K} {n r : ℕ}
    {e l m a b i j o q k : ℤ} {w D A c u d β I M : ℝ}
    (he : e=l+m) (ha : a=e+l) (hb : b=e+m+1)
    (hl : 2*i+o ≤ l) (hm : l ≤ m) (hi : 1 ≤ i)
    (hj : 0 ≤ j) (hi' : j ≤ i)
    (ho : 0 ≤ o) (hq : 0 ≤ q) (hq' : q ≤ m)
    (hk : 0 ≤ k+1+j) (hr : (r:ℤ) ≤ i+k+1+j)
    (hn : a-i ≤ (P.natDegree:ℤ))
    (hx : x ≠ 0) (hp : P ≠ 0) (hf : (X-C x)^n ∣ P)
    (hd : P.natDegree=n+r) (hD : 0 < D)
    (hw : 2*D ≤ w) (hd' : q*w ≤ d)
    (hu : ((m:ℝ)-q-1-j-k)*w ≤ u) (hu' : u < ((m:ℝ)+1/2)*w-d)
    (hA : A ≤ ((l:ℝ)+1/2-2*i-o)*w+((a:ℝ)+1/2)*D-c)
    (hc : ((i:ℝ)+j)*D ≤ c)
    (hβ : ((e:ℝ)-m/2-3/2+3*i/2)*w+d/2-((b:ℝ)-1/2)/2*D < β)
    (hI : I = ((a:ℝ)+i)*D-c+u)
    (hM : 2*(m:ℝ)*w-d ≤ M)
    (hz : ∀ t : ℕ, (l:ℝ)-m+k+j < t → P.coeff t ≠ 0 →
      M+t*D ≤ I ∨ ∃ v : ℝ, min I (M+t*D) ≤ v+t*D ∧ v < A-β) :
    25*e+4*(o-q) ≤ 8*(a+b+k) := by
  by_contra! hbad
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := budget he ha hb hl hm hi hi' ho hq hq'
    hk (Int.natCast_nonneg r) hr hn hbad
  have he' : (e:ℝ)=l+m := by exact_mod_cast he
  have ha' : (a:ℝ)=e+l := by exact_mod_cast ha
  have hb' : (b:ℝ)=e+m+1 := by exact_mod_cast hb
  have k1 : 0 ≤ 6*(m:ℝ)-12+14*i+4*o-2*q-4*j-4*k := by exact_mod_cast h1
  have k2 : 0 ≤ 10*(m:ℝ)-11+14*i+4*o-2*(q+j+k) := by exact_mod_cast h2
  have k3 : 4*(r:ℝ) ≤ 8*(m:ℝ)-2*l-27+32*i+8*o-4*q-8*j-8*k := by exact_mod_cast h3
  have k4 : 4*((r:ℝ)+1+((l:ℝ)-m+k+j)) ≤
        8*(m:ℝ)-2*l-27+32*i+8*o-4*q-8*j-8*k := by exact_mod_cast h4
  have k5 : 4*((r:ℝ)+1) ≤ 12*(m:ℝ)-10*l-25+32*i+8*o-4*q-4*k := by exact_mod_cast h5
  have k6 : (a:ℝ)-2*m+1 ≤ P.natDegree := by exact_mod_cast h6
  have k7 : (l:ℝ)-m+k+j < P.natDegree := by exact_mod_cast h7
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hright := right_end he' hb' hw hd' hu hA hβ hI (by linarith only [k1])
  have hlength := length he' ha' hb' hw hc hu hu' hA hβ hM (by linarith only [k2])
  have hleft := left_end hw hD.le (by linarith only [hm'] : (1:ℝ)/2 ≤ m)
      hc (by exact_mod_cast hj) hI hM hu'
  refine support hx hp hf hd hD ?_ k7 ?_ ?_ ?_ hz
  · exact hleft.trans_le (mul_le_mul_of_nonneg_right k6 hD.le)
  · linarith only [hright,mul_le_mul_of_nonneg_right k3 hD.le]
  · linarith only [hright,mul_le_mul_of_nonneg_right k4 hD.le]
  · linarith only [hlength,mul_le_mul_of_nonneg_right k5 hD.le]

#print axioms support
#print axioms degree

end ThreeCubesResearch.IX.Window
