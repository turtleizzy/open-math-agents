import Dec26CyclicRotation

/-! Descent from a rational pair to the cyclotomic binary cubic. -/
namespace ThreeCubesResearch.CyclicField
open Polynomial CyclicNorm

def Pair (f : ℚ[X]) : Prop := ∃ a b d : ℚ[X], d≠0 ∧ a^3+b^3=f*d^3

theorem strip_gcd {f g d p : ℚ[X]} (pf : Prime f) (hd : d ≠ 0)
    (h : g^3*p=f*d^3) : ∃ r : ℚ[X], r≠0 ∧ p=f*r^3 := by
  have ng : g ≠ 0 := by
    intro hz
    apply mul_ne_zero pf.ne_zero (pow_ne_zero 3 hd)
    rw [←h,hz]; simp
  have dg : g ∣ f*d := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (3:ℕ)≠0)).mp
    ⟨f^2*p,by linear_combination -f^2*h⟩
  obtain ⟨k,hk⟩ := dg
  have e : k^3=f^2*p := by
    apply mul_left_cancel₀ (pow_ne_zero 3 ng)
    rw [←mul_pow,←hk]
    linear_combination -f^2*h
  have fk : f∣k := pf.dvd_of_dvd_pow (show f ∣ k^3 from ⟨f*p,by rw [e]; ring⟩)
  obtain ⟨r,hfr⟩ := fk
  have er : d=g*r := by
    apply mul_left_cancel₀ pf.ne_zero
    rw [hk,hfr]
    ring
  refine ⟨r,fun hz => hd (by rw [er,hz,mul_zero]),?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 ng)
  rw [er] at h
  linear_combination h

theorem primitive_pair {f : ℚ[X]} (pf : Prime f) (h : Pair f) :
    ∃ a b d : ℚ[X], IsCoprime a b ∧ d≠0 ∧ a^3+b^3=f*d^3 := by
  obtain ⟨x,y,d,hd,e⟩ := h
  obtain ⟨a,b,ea,eb,unit⟩ := extract_gcd x y
  have hp : gcd x y ^ 3 * (a^3+b^3)=f*d^3 := by
    rw [←e]
    linear_combination -(x^2+x*(gcd x y*a)+(gcd x y*a)^2)*ea
      - (y^2+y*(gcd x y*b)+(gcd x y*b)^2)*eb
  obtain ⟨r,hr,ep⟩ := strip_gcd pf hd hp
  exact ⟨a,b,r,(gcd_isUnit_iff _ _).mp unit,hr,ep⟩

theorem small_section {f : ℚ[X]} {t q : ℚ}
    (hi : Irreducible (liftQ f)) (lf : f.leadingCoeff=q^3) (m : ℕ)
    (h : Small f t m) : Section f := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨a,b,d,hc,hd,e,hm⟩ := h
    have pf := prime_base hi
    have nd : d≠0 := by intro hz; simp [hz] at hd
    obtain ⟨fd,u,v,_,he⟩ := factorization hi hc e
    have ne := join_nonzero pf hc
    have drop := height_drop ne he (degree_pos pf nd e)
    let l := max a.natDegree b.natDegree
    have lc := join_lc a b (show l=max a.natDegree b.natDegree by rfl)
    rw [lc] at he
    rcases leading_pair lf e (show l=max a.natDegree b.natDegree by rfl) with hb|ha|hab
    · rw [hb,map_zero,mul_zero,add_zero,lift_C] at he
      exact first_case hd e he
    · rw [ha,map_zero,zero_add,map_mul,lift_C,mul_comm (C w)] at he
      exact second_case hd e he
    · have na : a.coeff l≠0 := by
        intro hz
        apply leadingCoeff_ne_zero.mpr ne
        rw [lc,hab,hz,neg_zero,map_zero,mul_zero,add_zero]
      rw [hab,map_neg,show base (a.coeff l)+w* -base (a.coeff l)=
        base (a.coeff l)*(1-w) by ring,map_mul,lift_C,map_sub,map_one] at he
      exact ih _ (drop.trans_le hm) (third_case pf lf hd na hc fd e he)

theorem descend {f : ℚ[X]} {q : ℚ} (hi : Irreducible (liftQ f)) (lf : f.leadingCoeff=q^3)
    (h : Pair f) : Section f := by
  obtain ⟨a,b,d,hc,hd,e⟩ := primitive_pair (prime_base hi) h
  obtain ⟨t,ht⟩ : ∃ t : ℚ, d.eval t ≠ 0 := by
    by_contra! bad
    exact hd (Polynomial.funext fun t => by rw [bad t,eval_zero])
  exact small_section (t:=t) hi lf _ ⟨a,b,d,hc,ht,e,le_rfl⟩

theorem reverse {f : ℚ[X]} (nf : f≠0) (h : Section f) : Pair f := by
  obtain ⟨a,b,d,hd,e⟩ := h
  let N := a^2+3*a*b+3*b^2
  have n : N≠0 := by
    intro hz
    have all (t : ℚ) : a.eval t=0 ∧ b.eval t=0 := by
      have l := congrArg (eval t) hz
      simp only [N,eval_add,eval_mul,eval_pow,eval_ofNat,eval_zero] at l
      have hb : b.eval t=0 := by nlinarith [sq_nonneg (2*a.eval t+3*b.eval t)]
      rw [hb] at l
      exact ⟨by nlinarith,hb⟩
    have ha : a=0 := Polynomial.funext fun t => by rw [(all t).1,eval_zero]
    have hb : b=0 := Polynomial.funext fun t => by rw [(all t).2,eval_zero]
    exact mul_ne_zero nf (pow_ne_zero _ hd) (by simpa [form,ha,hb] using e : f*d^3=0)
  refine ⟨-3*b*N+3*b^3,a*N-3*b^2*(a+b),d*N,mul_ne_zero hd n,?_⟩
  rw [mul_pow,←mul_assoc,e]
  unfold form N
  ring

theorem pair_iff_section {f : ℚ[X]} {q : ℚ} (hi : Irreducible (liftQ f))
    (lf : f.leadingCoeff=q^3) : Pair f ↔ Section f :=
  ⟨descend hi lf,reverse (prime_base hi).ne_zero⟩

end ThreeCubesResearch.CyclicField
