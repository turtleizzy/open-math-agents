import Dec26HQPadic
import Dec26HQResidual

/-! Test the two remaining trace polynomials at every rational parameter.
Allow arbitrary rational leading coefficients by keeping the shift k. -/

namespace ThreeCubesResearch.QuarticTrace
local notation "v" => padicValRat 3
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

variable {m a B c e l j : ℚ} {k : ℤ}

private theorem pure_v (hm : v m = -2+6*k) (he : e≠0)
    (heq : 12*m=e^4*(B^2+3)^3) (hj : 6*j=B*e^2*(9-B^2)) :
    2*v e = -2+3*k ∧ (j=0 ∨ 3*k ≤ v j) := by
  have hv := congrArg (padicValRat 3) heq
  rw [padicValRat.mul (by decide) (nz hm),val12,hm,padicValRat.mul
    (pow_ne_zero 4 he) (by positivity),padicValRat.pow,padicValRat.pow] at hv
  have hh : 2*v e = -2+3*k ∧ (B=0 ∨ 0 < v B) := by
    by_cases hb : B=0
    · subst B
      rw [zero_pow (by decide),zero_add,val3] at hv
      exact ⟨by omega,Or.inl rfl⟩
    have ht : v (B^2)≠v 3 := by rw [padicValRat.pow,val3]; omega
    have hs := (different (pow_ne_zero 2 hb) (by decide : (3:ℚ)≠0) ht).2
    rw [padicValRat.pow,val3] at hs
    exact ⟨by omega,Or.inr (by omega)⟩
  refine ⟨hh.1,?_⟩
  by_cases hz : j=0
  · exact Or.inl hz
  right
  have hn : B*e^2*(9-B^2) ≠ 0 := by rw [←hj]; exact mul_ne_zero (by decide) hz
  obtain ⟨hb,hr⟩ := mul_ne_zero_iff.mp hn
  have hb₀ := (mul_ne_zero_iff.mp hb).1
  have hp := hh.2.resolve_left hb₀
  have hw := congrArg (padicValRat 3) hj
  rw [padicValRat.mul (by decide) hz,val6,padicValRat.mul hb hr,
    padicValRat.mul hb₀ (pow_ne_zero 2 he),padicValRat.pow] at hw
  rw [sub_eq_add_neg] at hr hw
  have h₁ := padicValRat.min_le_padicValRat_add (p:=3) hr
  rw [val9,padicValRat.neg,padicValRat.pow] at h₁
  omega

theorem pure_avoid (h : Normal a B 0 e l j m) (he : e≠0) (hm : v m = -2+6*k) (t : ℚ) :
    v (short e (B*0/2) l j t) ≠ -2+3*k := by
  obtain ⟨hl,hj,heq⟩ := pure_data h he
  obtain ⟨ve,vj⟩ := pure_v hm he heq hj
  simp only [short,hl,mul_zero,zero_div,zero_mul,add_zero]
  by_cases hj0 : j=0
  · rw [hj0,add_zero]
    by_cases ht : t=0
    · rw [ht,zero_pow (by decide),mul_zero,padicValRat.zero]
      omega
    rw [padicValRat.mul he (pow_ne_zero 3 ht),padicValRat.pow]
    omega
  have hj1 := vj.resolve_left hj0
  by_cases ht : t=0
  · rw [ht,zero_pow (by decide),mul_zero,zero_add]
    omega
  apply avoid (mul_ne_zero he (pow_ne_zero 3 ht)) hj0
  rw [padicValRat.mul he (pow_ne_zero 3 ht),padicValRat.pow]
  omega

private theorem shift {w : ℚ} (hw : w≠0) (hv : v w≠0)
    {k : ℚ} (hk : k≠0) (hu : v k=0) :
    w+k ≠ 0 ∧ v (w+k)=min (v w) 0 := by
  simpa only [hu] using different hw hk (hv.trans_eq hu.symm)

private theorem even_v {u : ℚ} (hm : v m = -2+6*k) (he : e≠0) (hc : c≠0)
    (hl : 8*e*l=u*c^2) (hG : 288*e^4=c^3*(2-u)*(2+u))
    (hF : 128*m*(u-2)= -c^3*(u-6)^3) :
    l≠0 ∧ ((2*v e = -2+3*k ∧ 5*k ≤ 2*v l) ∨ v e+6*k=3*v l) := by
  have hne : c^3*(2-u)*(2+u) ≠ 0 := by rw [←hG]; positivity
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hne
  have h₃ := (mul_ne_zero_iff.mp h₁).2
  have h4 : u-2≠0 := sub_ne_zero.mpr (sub_ne_zero.mp h₃).symm
  have h5 : 128*m ≠ 0 := mul_ne_zero (by decide) (nz hm)
  have h6 : (u-6)^3≠0 := (mul_ne_zero_iff.mp
    (show -c^3*(u-6)^3 ≠ 0 by rw [←hF]; exact mul_ne_zero h5 h4)).2
  have hv := congrArg (padicValRat 3) hF
  rw [padicValRat.mul h5 h4,padicValRat.mul (by decide) (nz hm),val128,hm,
    padicValRat.mul (neg_ne_zero.mpr (pow_ne_zero 3 hc)) h6,padicValRat.neg,
    padicValRat.pow,padicValRat.pow] at hv
  have hd : v (u-2)≠0 := by omega
  have sp := shift h4 hd (by decide : (2:ℚ)≠0) val2
  rw [sub_add_cancel] at sp
  have sp' := shift h4 hd (by decide : (4:ℚ)≠0) val4
  rw [show u-2+4=2+u by ring] at sp'
  have sm := shift h4 hd (by decide : (-4:ℚ)≠0)
    (by rw [padicValRat.neg,val4])
  rw [show u-2+ -4=u-6 by ring] at sm
  have ht := congrArg (padicValRat 3) hG
  rw [padicValRat.mul (by decide) (pow_ne_zero 4 he),val288,padicValRat.pow,
    padicValRat.mul h₁ h₂,padicValRat.mul (pow_ne_zero 3 hc) h₃,padicValRat.pow,
    show 2-u= -(u-2) by ring,padicValRat.neg] at ht
  have hn : l≠0 := (mul_ne_zero_iff.mp (show 8*e*l≠0 by
    rw [hl]; exact mul_ne_zero sp.1 (pow_ne_zero 2 hc))).2
  have hi := congrArg (padicValRat 3) hl
  rw [padicValRat.mul (by positivity) hn,padicValRat.mul (by decide) he,val8,
    padicValRat.mul sp.1 (pow_ne_zero 2 hc),padicValRat.pow] at hi
  exact ⟨hn,by omega⟩

theorem even_avoid (h : Normal a 0 c e l j m) (he : e≠0) (hc : c≠0)
    (hm : v m = -2+6*k) (t : ℚ) : v (short e (0*c/2) l j t) ≠ -2+3*k := by
  obtain ⟨u,hj,hl,hG,hF⟩ := even_ratio h he hc
  obtain ⟨hn,hv⟩ := even_v hm he hc hl hG hF
  simp only [short,hj,zero_mul,zero_div,add_zero]
  by_cases ht : t=0
  · rw [ht,zero_pow (by decide),mul_zero,mul_zero,zero_add,padicValRat.zero]
    omega
  apply avoid (mul_ne_zero he (pow_ne_zero 3 ht)) (mul_ne_zero hn ht)
  rw [padicValRat.mul he (pow_ne_zero 3 ht),padicValRat.pow,padicValRat.mul hn ht]
  omega

#print axioms even_avoid
#print axioms pure_avoid
end ThreeCubesResearch.QuarticTrace
