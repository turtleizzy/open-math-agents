import Dec27IDRadialRotation

/-! Explicit independence over each two-power coefficient ring. -/
namespace ThreeCubesResearch.ID.Radial
open WeierstrassCurve.Affine CollinearMarkDivision

section Abstract
variable {G : Type} [AddCommGroup G] {P Q : G} {a b : ℕ}

private theorem even (hp : addOrderOf P=2) (hq : addOrderOf Q=2)
    (hne : P≠Q) (h : a • P + b • Q=0) : 2∣a ∧ 2∣b := by
  have e1 : (a%2) • P=a • P := by rw [←hp,mod_addOrderOf_nsmul]
  have e2 : (b%2) • Q=b • Q := by rw [←hq,mod_addOrderOf_nsmul]
  obtain ⟨hz,hn⟩ := addOrderOf_eq_prime_iff.mp hp
  obtain ⟨_,hm⟩ := addOrderOf_eq_prime_iff.mp hq
  rw [←e1,←e2] at h
  rcases (show a%2=0 ∨ a%2=1 by omega) with d|d <;>
    rcases (show b%2=0 ∨ b%2=1 by omega) with e|e
  · omega
  · simp [d,e,hm] at h
  · simp [d,e,hn] at h
  · simp only [d,e,one_smul] at h
    rw [two_nsmul] at hz
    exact (hne (add_left_cancel (hz.trans h.symm))).elim

theorem independent (r : ℕ)
    (hp : addOrderOf (((2:ℕ)^r) • P)=2) (hq : addOrderOf (((2:ℕ)^r) • Q)=2)
    (hne : ((2:ℕ)^r) • P≠((2:ℕ)^r) • Q) (h : a • P + b • Q=0) :
    2^(r+1)∣a ∧ 2^(r+1)∣b := by
  induction r generalizing P Q a b with
  | zero =>
    simp only [pow_zero,one_smul] at hp hq hne
    exact even hp hq hne h
  | succ r ih =>
    have hs : a • ((2:ℕ)^(r+1) • P)+b • ((2:ℕ)^(r+1) • Q)=0 := by
      rw [smul_comm a,smul_comm b,←smul_add,h,smul_zero]
    obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := even hp hq hne hs
    rw [hc,hd,mul_comm 2 c,mul_comm 2 d,mul_smul,mul_smul] at h
    rw [pow_succ (2:ℕ) r,mul_smul] at hp hq
    rw [pow_succ (2:ℕ) r,mul_smul,mul_smul] at hne
    obtain ⟨hc',hd'⟩ := ih hp hq hne h
    rw [pow_succ',hc,hd]
    exact ⟨mul_dvd_mul_left 2 hc',mul_dvd_mul_left 2 hd'⟩

end Abstract

private theorem root {K : Type} [Field K] [Finite K] {n : K} (hn : ¬ ∃ x : K, n=x^3) :
    ∃ w : K, w^3=1 ∧ w≠1 := by
  have bad : ¬ Function.Injective (fun x : K => x^3) := by
    intro hi
    obtain ⟨t,ht⟩ := (Finite.injective_iff_surjective.mp hi) n
    exact hn ⟨t,ht.symm⟩
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨x,y,hxy,hne⟩ := bad
  have hy : y≠0 := by
    intro h
    apply hne
    rw [h] at hxy ⊢
    exact eq_zero_of_pow_eq_zero (by simpa using hxy : x^3=0)
  exact ⟨x/y,by rw [div_pow,hxy,div_self (pow_ne_zero 3 hy)],
    by intro e;exact hne ((div_eq_one_iff_eq hy).mp e)⟩

theorem Rates.pair_order (R : Rates) {p : ℕ} [Fact p.Prime]
    (h2 : ¬ (p:ℤ)∣2) (h3 : ¬ (p:ℤ)∣3)
    {n : ZMod p} (hn : ¬ ∃ x : ZMod p, n=x^3) (i : ℕ)
    (h : (p:ℤ)∣D (R.m i) (R.l i)) :
    ∃ b : ZMod p, b≠0 ∧ ∃ P Q : (short b).Point,
      ((2:ℕ)^(i+2)) • P=0 ∧ ((2:ℕ)^(i+2)) • Q=0 ∧
      ∀ a c : ℕ, a • P+c • Q=0 → 2^(i+2)∣a ∧ 2^(i+2)∣c := by
  obtain ⟨b,hb,P,hp⟩ := R.order h2 h3 i h
  obtain ⟨w,hw,hw'⟩ := root hn
  have h2' : (2:ZMod p)≠0 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (2:ℤ) p).not.mpr h2
  have top : addOrderOf (((2:ℕ)^(i+1)) • P)=2 := by
    have nz : (2:ℕ)^(i+1)≠0 := by positivity
    have dv : (2:ℕ)^(i+1)∣addOrderOf P := ⟨2,by rw [hp,pow_succ (2:ℕ) (i+1)]⟩
    rw [addOrderOf_nsmul_of_dvd nz dv,hp,pow_succ (2:ℕ) (i+1)]
    exact Nat.mul_div_cancel_left _ (by positivity)
  obtain ⟨hz,hu⟩ := addOrderOf_eq_prime_iff.mp top
  have hP : P≠0 := by intro e; simp [e] at hu
  obtain ⟨Q,hQ⟩ := pair_exists hw hP
  obtain ⟨toQ,hne⟩ := Pair.distinct h2' hb hw' (hQ.iterate hw _ hu) top
  have hz' := (addOrderOf_eq_prime_iff.mp toQ).1
  refine ⟨b,hb,P,Q,?_,?_,fun a c h => independent (i+1) top toQ hne h⟩
  · rw [pow_succ' (2:ℕ) (i+1),mul_smul]
    exact hz
  · rw [pow_succ' (2:ℕ) (i+1),mul_smul]
    exact hz'

#print axioms independent
#print axioms Rates.pair_order

end ThreeCubesResearch.ID.Radial
