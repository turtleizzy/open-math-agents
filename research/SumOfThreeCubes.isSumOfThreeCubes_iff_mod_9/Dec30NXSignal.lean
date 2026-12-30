import Dec30NXRootHeight

/-! The bounded-ratio consequence and the exceptional discrete value zero. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Root
variable {n c Z t m₀ q R x A r B : ℤ}

def ceiling (n : ℤ) := 2*(|n| + (15*n^2+(15*n^2)^3)^3)

theorem Trace.zero (h : Trace n c Z t m₀ 0) (hn : n≠0) : c≤ceiling n := by
  have e : m₀^3+14*n*t*m₀+15*n^2=0 := by
    have := h.first
    rw [zero_mul] at this
    omega
  have hm : m₀ ∣ 15*n^2 := ⟨-m₀^2-14*n*t,by linear_combination e⟩
  have nz : 0<15*n^2 := by positivity
  have mb : |m₀|≤15*n^2 := by
    exact Int.le_of_dvd nz (by rwa [abs_dvd])
  have mne : m₀≠0 := by intro z;rw [z,zero_dvd_iff] at hm;omega
  have tp : |t|≤15*n^2+(15*n^2)^3 := by
    have e' : 14*n*m₀*t = -(15*n^2+m₀^3) := by linear_combination e
    have q₀ := abs_add_le (15*n^2) (m₀^3)
    rw [←abs_neg,←e',abs_mul,abs_of_pos nz,abs_pow] at q₀
    have lt := abs_pos.mpr (show 14*n*m₀≠0 by exact mul_ne_zero (mul_ne_zero (by decide) hn) mne)
    linarith only [q₀,pow_le_pow_left₀ (abs_nonneg _) mb 3,
      mul_le_mul_of_nonneg_right (show 1≤|14*n*m₀| by omega) (abs_nonneg t)]
  have pc := h.hc
  have zn : Z≠0 := by intro z;have := h.nz;rw [z] at this;norm_num at this;omega
  have zl : 1≤|Z| := by have := abs_pos.mpr zn;omega
  have tr := abs_sub n (t^3)
  rw [abs_pow] at tr
  unfold ceiling
  linarith only [h.control,mul_le_mul_of_nonneg_right zl pc.le,
    tr,pow_le_pow_left₀ (abs_nonneg _) tp 3]

theorem Row.bounded (h : Row n x c A r B) (hn : ∀ a : ℤ, n≠a^3)
    (hr : 1≤R)
    (hc : 4*|n| + 32*R^4<c) (sz : c^2≤R*|A|) :
    ∃ Z t m₀ q, Trace n c Z t m₀ q ∧ |Z| ≤ (2+4*R)*c := by
  have nf : 4*n≠c^3 := by
    intro e
    have cc := le_self_pow₀ (by have := h.bc;omega : 1≤c) (by decide : (3:ℕ)≠0)
    linarith only [cc,hc,e,le_abs_self n,show 0≤R^4 by positivity]
  obtain ⟨v,u,w,t,r₀,ce,rt,f⟩ := h.extract
  obtain ⟨q,g⟩ := f.trace (f.unzero hn)
  rw [←ce] at g
  have t3 := bound_t hr hc nf h.level rt sz
  have d := abs_sub n (t^3)
  rw [abs_pow] at d
  have b : |n| ≤ c^2 := by
    have : 0 ≤ 32*R^4 := by positivity
    exact le_trans (by linarith only [hc,this,abs_nonneg n] : |n| ≤ c) (le_self_pow₀ (by have := h.bc;omega) (by decide))
  refine ⟨_,_,_,q,g,?_⟩
  apply le_of_mul_le_mul_right _ h.bc
  linarith only [g.control,t3,d,b]

#print axioms Trace.zero
#print axioms Row.bounded
end Root

end ThreeCubesResearch.NX
