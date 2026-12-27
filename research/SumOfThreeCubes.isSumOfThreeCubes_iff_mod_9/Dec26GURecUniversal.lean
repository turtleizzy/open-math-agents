import Dec26GURecFiber

/-! A fixed-level reciprocal family with everywhere locally integral
residual curves. The integer square test is still required. -/
namespace ThreeCubesResearch.GURec
open QuadraticIntegralPairFibers

variable {n s K Q R L e : ℤ} {M : ℕ}

structure Family (n e H s K Q R L : ℤ) (M : ℕ) : Prop extends Lifted n s K Q R L where
  large_s : H< |s|
  large_K : H< |K|
  large_Q : H< |Q|
  s_mod : s ≡ e [ZMOD (M:ℤ)]
  k_mod : K ≡ e [ZMOD (M:ℤ)]
  s_level : s ≡ e [ZMOD (n*4)]
  k_level : K ≡ e [ZMOD (n*4)]
  all_p : ∀ (p : ℕ) [Fact p.Prime], ∃ t y : ℤ_[p], form (s:ℤ_[p]) K R t y=0

theorem positive (hn : 0<n) (h₄ : n%9≠4) (h₅ : n%9≠5)
    (hm : M≠0) (hc : IsCoprime (n*4) (M:ℤ)) (H : ℤ) :
    ∃ s K Q R L : ℤ, Family n (pairSum n) H s K Q R L M := by
  by_cases hd : 3∣n*4
  · obtain ⟨s,K,Q,R,L,h,hs,hk,hq,es,ek,sn,kn⟩ := large_row hn (unit_sum n) hm hc H
    exact ⟨s,K,Q,R,L,h,hs,hk,hq,es,ek,sn,kn,h.everywhere h₄ h₅ (sn.of_dvd hd)⟩
  have cc : IsCoprime (n*4) ((3*M:ℕ):ℤ) := by
    push_cast
    exact (Int.prime_three.coprime_iff_not_dvd.mpr hd).symm.mul_right hc
  obtain ⟨s,K,Q,R,L,h,hs,hk,hq,es,ek,sn,kn⟩ :=
    large_row hn (unit_sum n) (show 3*M≠0 by positivity) cc H
  push_cast at es ek
  exact ⟨s,K,Q,R,L,h,hs,hk,hq,es.of_dvd (dvd_mul_left _ _),ek.of_dvd (dvd_mul_left _ _),
    sn,kn,h.everywhere h₄ h₅ (es.of_dvd (dvd_mul_right _ _))⟩

theorem Family.neg {H : ℤ} (h : Family n e H s K Q R L M) :
    Family (-n) (-e) H (-s) (-K) Q R (-L) M := by
  have c : Row (-n) (-s) (-K) Q R (-L) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · linear_combination -h.sum
    · linear_combination -h.prod
    · linear_combination h.left
    · linear_combination h.right
    · simpa [IsCoprime.neg_left_iff,IsCoprime.neg_right_iff] using h.pair
    · simpa [IsCoprime.neg_left_iff,IsCoprime.neg_right_iff] using h.unit
    · simpa [IsCoprime.neg_left_iff,IsCoprime.neg_right_iff] using h.other
  have cp : Lifted (-n) (-s) (-K) Q R (-L) := by
    exact ⟨c,by simpa using h.gap_s,by simpa using h.gap_K,h.norm_s.neg,by simpa using h.norm_K.neg⟩
  refine ⟨cp,by simpa using h.large_s,by simpa using h.large_K,h.large_Q,h.s_mod.neg,
    h.k_mod.neg,?_,?_,?_⟩
  · exact h.s_level.neg.of_dvd (by simp)
  · exact h.k_level.neg.of_dvd (by simp)
  intro p hp
  obtain ⟨t,y,eq⟩ := h.all_p p
  refine ⟨t,-y,?_⟩
  push_cast
  unfold form at *
  linear_combination eq

theorem fixed_level (hn : n≠0) (h₄ : n%9≠4) (h₅ : n%9≠5)
    (hm : M≠0) (hc : IsCoprime (n*4) (M:ℤ)) :
    ∃ e : ℤ, (e=1 ∨ e= -1) ∧ ∀ H : ℤ,
      ∃ s K Q R L : ℤ, Family n e H s K Q R L M := by
  rcases hn.lt_or_gt with neg|pos
  · have cp : IsCoprime (-n*4) (M:ℤ) := by simpa [IsCoprime.neg_left_iff] using hc
    have he : -pairSum (-n)=1 ∨ -pairSum (-n)= -1 := by rcases unit_sum (-n) with h|h <;> omega
    refine ⟨_,he,fun H => ?_⟩
    obtain ⟨s,K,Q,R,L,h⟩ := positive (neg_pos.mpr neg) (by omega) (by omega) hm cp H
    exact ⟨-s,-K,Q,R,-L,by simpa using h.neg⟩
  exact ⟨pairSum n,unit_sum n,positive pos h₄ h₅ hm hc⟩

#print axioms fixed_level
end ThreeCubesResearch.GURec
