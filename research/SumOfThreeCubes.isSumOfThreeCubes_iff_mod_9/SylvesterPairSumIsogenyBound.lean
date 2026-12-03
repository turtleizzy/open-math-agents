import SylvesterDifferentFiber

/-! Archimedean bound for the two possible sextic-twist classes. The CM and
valuation inputs leading to the hypotheses are described in the companion note. -/
namespace ThreeCubesResearch.SylvesterPairSumIsogenyBound

private theorem square_gap (a v n : ℤ) (nz : n≠0) (eq : a^2-v^2=4*n^2) :
    |a|≤n^2+1 := by
  have ha := abs_nonneg a
  have hv := abs_nonneg v
  have he : |a|^2-|v|^2=4*n^2 := by simpa only [sq_abs] using eq
  have hp : 0<n^2 := sq_pos_of_ne_zero nz
  have bigger : |v| < |a| := by
    by_contra! bad
    have := mul_nonneg (sub_nonneg.mpr bad) (add_nonneg hv ha)
    nlinarith only [this,he,hp]
  have gap : |v|+2≤|a| := by
    by_contra! bad
    have e : |a|=|v|+1 := by omega
    rw [e] at he
    have parity : 2*|v|+1=4*n^2 := by linarith only [he]
    omega
  have step := mul_nonneg (show 0≤|a|-2-|v| by omega) (show 0≤|a|-2+|v| by omega)
  nlinarith only [step,he]

theorem coefficient_bound {a n : ℤ} (nz : n≠0)
    (h : (∃ v : ℤ, a*(a-4*n)=v^2) ∨ a*(a-4*n)<0) :
    |a-4*n|≤(|n|+1)^2 := by
  rcases h with ⟨v,hv⟩|neg
  · have h₁ := square_gap (a-2*n) v n nz (by linarith only [hv])
    have h₂ := abs_sub (a-2*n) (2*n)
    rw [abs_mul,show |(2:ℤ)|=2 by decide] at h₂
    rw [show a-2*n-2*n=a-4*n by ring] at h₂
    nlinarith only [h₁,h₂,sq_abs n]
  · have localBound : |a-4*n|≤4*|n| := by
      rcases mul_neg_iff.mp neg with ⟨ha,hs⟩|⟨ha,hs⟩
      · rw [abs_of_neg hs,abs_of_pos (by omega : 0<n)];omega
      · rw [abs_of_pos hs,abs_of_neg (by omega : n<0)];omega
    nlinarith only [localBound,sq_nonneg (|n|-1)]

theorem mark_bound {p a n : ℤ} (hp : 0≤p) (nz : n≠0) (ha : a-4*n≠0)
    (dv : p^2∣a-4*n) (h : (∃ v : ℤ, a*(a-4*n)=v^2) ∨ a*(a-4*n)<0) :
    p≤|n|+1 := by
  have h₁ : ((p^2).natAbs:ℤ)≤((a-4*n).natAbs:ℤ) := by
    exact_mod_cast Int.natAbs_le_of_dvd_ne_zero dv ha
  rw [Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg (sq_nonneg p)] at h₁
  have h₂ := coefficient_bound nz h
  by_contra! bad
  have := mul_pos (show 0<p-(|n|+1) by omega) (show 0<p+(|n|+1) by have := abs_nonneg n;omega)
  nlinarith only [this,h₁,h₂]

/-- The valuation of a marked sextic coefficient gives an actual square divisor. -/
private theorem divisor_of_class (p : ℕ) [Fact p.Prime] (hp : 3<p) {d b : ℤ}
    (hd : d≠0) (hb : b≠0) {c u : ℚ} (hc : c=1 ∨ c= -27) (hu : u≠0)
    (he : (d:ℚ)^3*b=c*(p:ℚ)^2*u^6) : (p:ℤ)^2∣b := by
  have pp : p.Prime := Fact.out
  have pd : (d:ℚ)≠0 := by exact_mod_cast hd
  have pb : (b:ℚ)≠0 := by exact_mod_cast hb
  have pq : (p:ℚ)≠0 := by exact_mod_cast pp.ne_zero
  have cn : c≠0 := by rcases hc with rfl|rfl <;> norm_num
  have cv : padicValRat p c=0 := by
    rcases hc with rfl|rfl
    · simp
    · rw [show (-27:ℚ)= -((3:ℤ):ℚ)^3 by norm_num,padicValRat.neg,padicValRat.pow,
        padicValRat.of_int,padicValInt.eq_zero_of_not_dvd]
      · simp
      · intro dv
        have bound := Int.natAbs_le_of_dvd_ne_zero dv (by decide : (3:ℤ)≠0)
        have small : p≤3 := by simpa using bound
        omega
  have ev := congrArg (padicValRat p) he
  rw [padicValRat.mul (pow_ne_zero _ pd) pb,
      padicValRat.mul (mul_ne_zero cn (pow_ne_zero _ pq)) (pow_ne_zero _ hu),
      padicValRat.mul cn (pow_ne_zero _ pq),padicValRat.pow,padicValRat.pow,padicValRat.pow,
      padicValRat.self pp.one_lt,padicValRat.of_int,padicValRat.of_int,cv] at ev
  norm_num at ev
  exact (padicValInt_dvd_iff 2 b).2 (Or.inr (by omega))

/-- Full arithmetic bound under either sextic ratio from the rational j=0 CM criterion. -/
theorem prime_sextic_bound (p : ℕ) [Fact p.Prime] (hp : 3<p) {n d : ℤ}
    (hn : n≠0) (hd : d≠0) (hb : d^3-4*n≠0) {c u : ℚ}
    (hc : c=1 ∨ c= -27) (hu : u≠0)
    (he : (d:ℚ)^3*(d^3-4*n)=c*(p:ℚ)^2*u^6) : (p:ℤ)≤|n|+1 := by
  have he' : (d:ℚ)^3*((d^3-4*n:ℤ):ℚ)=c*(p:ℚ)^2*u^6 := by push_cast;exact he
  apply mark_bound (by positivity) hn hb (divisor_of_class p hp hd hb hc hu he')
  rcases hc with rfl|rfl
  · left
    have hr : IsSquare (((d^3*(d^3-4*n):ℤ):ℚ)) := by
      refine ⟨(p:ℚ)*u^3,?_⟩
      push_cast;linear_combination he
    obtain ⟨v,hv⟩ := Rat.isSquare_intCast_iff.mp hr
    exact ⟨v,by simpa only [sq] using hv⟩
  · right
    have pw : 0<(p:ℚ)^2 := by positivity
    have minus : (-27:ℚ)*(p:ℚ)^2*u^6<0 := by
      apply mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) pw)
      have u₂ : 0<u^2 := sq_pos_of_ne_zero hu
      rw [show u^6=(u^2)^3 by ring]
      exact pow_pos u₂ _
    have neg : (d:ℚ)^3*(d^3-4*n)<0 := he.trans_lt minus
    exact_mod_cast neg

end ThreeCubesResearch.SylvesterPairSumIsogenyBound
#print axioms ThreeCubesResearch.SylvesterPairSumIsogenyBound.coefficient_bound
#print axioms ThreeCubesResearch.SylvesterPairSumIsogenyBound.mark_bound

#print axioms ThreeCubesResearch.SylvesterPairSumIsogenyBound.prime_sextic_bound
