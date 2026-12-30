import Dec30IXCrossEscape
import Dec30IXCrossRows

/-! An unbounded collection of rational cube classes of odd levels. -/
namespace ThreeCubesResearch.IX.Cross

set_option maxHeartbeats 900000

theorem rational_factor {v d : ℤ} {s : ℚ} (hv : 0 < v) (hd : 0 < d)
    (h : (v:ℚ)=d*s^3) : ∃ e a : ℤ, 0 < e ∧ e ≤ d ∧ 0 < a ∧ v=e*a^3 := by
  have ht := s.den_pos
  have ht' : (s.den:ℚ) ≠ 0 := by positivity
  have hq : (v:ℚ)*s.den^3=d*s.num^3 := by
    rw [← s.num_div_den, div_pow, ← mul_div_assoc] at h
    exact (eq_div_iff (by positivity)).mp h
  have hz : v*(s.den:ℤ)^3=d*s.num^3 := by exact_mod_cast hq
  have hn := congrArg Int.natAbs hz
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hn
  have hdv : s.den^3 ∣ d.natAbs := by
    apply (Nat.Coprime.pow 3 3 s.reduced.symm).dvd_of_dvd_mul_right
    rw [← hn]
    exact dvd_mul_left _ _
  obtain ⟨e,he⟩ := hdv
  have hp : 0 < s.den^3 := by positivity
  have hf : v.natAbs=e*s.num.natAbs^3 := by
    apply Nat.eq_of_mul_eq_mul_right hp
    rw [hn,he]
    ring
  have he' : 0 < e := Nat.pos_of_ne_zero (by intro q; rw [q,mul_zero] at he; omega)
  have ha : 0 < s.num.natAbs := Nat.pos_of_ne_zero (by
    intro q
    rw [q] at hf
    norm_num at hf
    omega)
  have hl : e ≤ d.natAbs := he.symm ▸ Nat.le_mul_of_pos_left _ hp
  refine ⟨e,s.num.natAbs,by omega,by omega,by omega,?_⟩
  rw [← Int.natAbs_of_nonneg hv.le]
  exact_mod_cast hf

/-- For each bound, an odd level congruent to three modulo eighteen
supports the rows and avoids every positive rational cube class
represented by an integer at most the bound. -/
theorem hard_classes (M : ℤ) :
    ∃ v : ℤ, M < v ∧ 775 ≤ v ∧ v%18=1 ∧
      M < 3*v*(v-72)^3 ∧ 3*v*(v-72)^3%18=3 ∧ Rows (3*v*(v-72)^3) v ∧
      ∀ d : ℤ, 0 < d → d ≤ M → ∀ r : ℚ, ((3*v*(v-72)^3:ℤ):ℚ) ≠ d*r^3 := by
  obtain ⟨v,⟨hv',w,g⟩,ex⟩ := escape (9*max M 0)
  have hv : M < v := by
    by_contra! t
    exact ex v 1 g.1 (by omega) (by norm_num) (by ring)
  refine ⟨v,hv,hv',w,hv.trans_le ?_,?_,many_rows v g w,?_⟩
  · have hu : 0 < (v-72)^3 := by
      have : 0 < v-72 := by omega
      positivity
    nlinarith only [hv',hu,mul_nonneg (show 0 ≤ v by omega)
      (show 0 ≤ (v-72)^3-1 by omega)]
  · obtain ⟨q,e⟩ : ∃ q : ℤ, v=18*q+1 := ⟨v/18, by omega⟩
    rw [e]
    ring_nf
    omega
  · intro d hd hM r hr
    have ht : 0 < (v:ℚ)-72 := by exact_mod_cast (show 0 < v-72 by omega)
    have eq : (v:ℚ)=((9*d:ℤ):ℚ)*(r/(3*(v-72)))^3 := by
      push_cast at hr ⊢
      field_simp
      linear_combination 9*hr
    obtain ⟨e,a,he,hl,ha,x⟩ := rational_factor g.1 (by positivity) eq
    exact ex e a he (by omega) ha x

#print axioms rational_factor
#print axioms hard_classes

end ThreeCubesResearch.IX.Cross
