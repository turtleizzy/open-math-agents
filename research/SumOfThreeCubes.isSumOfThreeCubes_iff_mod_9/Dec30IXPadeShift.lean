import Dec30IXConeSparse

/-! A long jet at the center and large rational powers on the two ends. -/
namespace ThreeCubesResearch.IX.Pade

open Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- A negative Laurent term near the exponent zero, after clearing X^b. -/
theorem below {F : K[X]} {a : K} {b d w : ℕ}
    (ha : a ≠ 0) (hf : F ≠ 0)
    (hr : (X-C a)^(b-w) ∣ F)
    (hd : b ≤ F.natDegree) (hd' : F.natDegree ≤ b+d)
    (hb : d+w < b) :
    ∃ j, j < b ∧ b ≤ j+d+w+1 ∧ F.coeff j ≠ 0 := by
  by_contra! h
  have hs := ThreeCubesResearch.IX.Cone.support_gap (i:=b-(d+w+1)) (j:=b-1)
    ha hf hr (by omega) (fun j hj hj' => h j (by omega) (by omega))
  omega

/-- A positive term above the other column's degree r. The bottom t
is removed before this test. -/
theorem above {F : K[X]} {a : K} {r b i w t j : ℕ}
    (ha : a ≠ 0) (hf : F ≠ 0)
    (hr : (X-C a)^(b-i-w) ∣ F)
    (h0 : F.coeff 0 ≠ 0)
    (hd : r < F.natDegree+t) (hd' : F.natDegree+t ≤ r+b)
    (ht : j+i ≤ t) (hj : j ≤ r)
    (hb : i+w ≤ b) :
    ∃ k, r < k+t ∧ k+t ≤ 2*r-j+i+w+1 ∧ F.coeff k ≠ 0 := by
  have hm := natDegree_le_of_dvd hr hf
  rw [natDegree_pow,natDegree_X_sub_C] at hm
  rcases le_or_gt t r with h|h
  · rcases le_or_gt (F.natDegree+t) (2*r-j+i+w+1) with h1|h1
    · exact ⟨F.natDegree,hd,h1,mem_support_iff.mp (natDegree_mem_support_of_nonzero hf)⟩
    by_contra! he
    have hs := ThreeCubesResearch.IX.Cone.support_gap
      (i:=r+1-t) (j:=2*r-j+i+w+1-t) ha hf hr (by omega)
      (fun n hn hn' => he n (by omega) (by omega))
    omega
  exact ⟨0,by omega,by omega,h0⟩

theorem tie {W w i r l k d o o' : ℝ}
    (hw : 0 ≤ W)
    (h : l ≤ k+i) (hd : d ≤ l)
    (h0 : w ≤ W*(l+d+o')) (h1 : w ≤ W*(2*r-2*k+o)) :
    w ≤ W*(r+i+(o+o')/2) := by
  linarith only [h0,h1,mul_le_mul_of_nonneg_left h hw,mul_le_mul_of_nonneg_left hd hw]

/-- Combining the support bound on both shifted reductions with
the long rational contact at the unshifted direction. -/
theorem conflict {W w i r d q o o' c t : ℝ}
    (hw : 3 ≤ W) (hw' : W ≤ 3+1/80)
    (hi : i ≤ 1/360) (hr : r ≤ 1/8)
    (ho : i+(o+o')/2 ≤ 1/160)
    (hq : q ≤ 1/120)
    (hd : 1/2 ≤ d)
    (h0 : w ≤ W*(r+i+(o+o')/2))
    (hc : c+3/10 ≤ t) (h1 : w < d → t ≤ c+i+q+2*w/W) : False := by
  have h2 : w < 2/5 := by
    linarith only [h0,hw',mul_le_mul_of_nonneg_left (show r+i+(o+o')/2 ≤ 1/8+1/160
      from by linarith only [hr,ho]) (by linarith only [hw] : 0 ≤ W)]
  have h3 : 2*w/W < 4/15 := by
    rw [div_lt_iff₀ (by linarith only [hw] : 0 < W)]
    linarith only [h2,hw]
  linarith only [h3,hq,hc,hi,h1 (by linarith only [h2,hd])]

#print axioms below
#print axioms above
#print axioms tie
#print axioms conflict

end ThreeCubesResearch.IX.Pade
