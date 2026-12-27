import Dec27CRSplitChart

/-! A norm identity confining all possible inert divisors to one integer. -/

namespace ThreeCubesResearch.CRSplit

variable {m H K B C D t z : ℤ}

theorem Chart.mod_CD (c : Chart m H K B C D t z) (h3 : ¬3 ∣ m) :
    C ≡ 1 [ZMOD 3] ∧ D ≡ 1 [ZMOD 3] := by
  have hb : B ≡ 1 [ZMOD 3] := by rw [c.s.e];exact residual_mod h3 c.s.kmod H
  have h1 := (square_mod h3).mul (c.s.kmod.pow 4)
  have h2 := hb.mul c.s.hmod
  norm_num at h1 h2
  rw [c.ce,c.de,mul_assoc 24]
  unfold Int.ModEq at *
  constructor <;> omega

theorem Chart.mod_z (c : Chart m H K B C D t z) (h3 : ¬3 ∣ m) :
    z ≡ 1 [ZMOD 3] := by
  obtain ⟨hc,hd⟩ := c.mod_CD h3
  have h := hd.mul_right z
  rw [one_mul,c.e] at h
  unfold Int.ModEq at *
  omega

theorem Chart.nonzero (c : Chart m H K B C D t z) (h3 : ¬3 ∣ m) :
    m^2*C^3-3*D^3≠0 := by
  have h := residual_mod h3 (c.mod_CD h3).1 D
  unfold Int.ModEq at h
  omega

theorem Chart.identity (c : Chart m H K B C D t z) :
    4*B*H^3*(m^2*z^3-3) =
      (2*B+3*m^2*K^2*(H*z-K))^2+3*(m*t*(H*z-K))^2 := by
  linear_combination m^2*(H*z-K)^2*(c.e-z*c.de+c.ce)+
    4*(-B+2*K*m^2*(H*z-K)^2)*c.s.e

theorem Chart.restrict (c : Chart m H K B C D t z) (h3 : ¬3 ∣ m)
    {p : ℕ} (hp : p.Prime) (bad : p%3≠1) (hd : (p:ℤ)∣m^2*z^3-3) :
    (p:ℤ)∣m^2*C^3-3*D^3 := by
  have gt : 3<p := by
    have := hp.two_le
    by_contra! hl
    interval_cases p
    · have sp : Split 1 := by
        intro q hq d
        exact ((Nat.prime_iff_prime_int.mp hq).not_isUnit (isUnit_of_dvd_one d)).elim
      have h := no_two sp c.pair
      norm_num at h hd
      omega
    · have h := residual_mod h3 (c.mod_z h3) 1
      norm_num at h hd
      unfold Int.ModEq at h
      omega
  have hi : p%3=2 := by
    have h : ¬3 ∣ p := by
      intro d
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp d
      omega
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  have hn := congrArg (fun x : ℤ => (x:ZMod p)) c.identity
  have he := congrArg (fun x : ℤ => (x:ZMod p)) c.e
  push_cast at hv hn he
  rw [hv,mul_zero] at hn
  obtain ⟨h2,h3⟩ := prime_two_three hp gt
  have hb : (B:ZMod p)≠0 := cast_ne (fun d => bad (c.s.bs p hp d))
  obtain ⟨hx,hy⟩ := inert_norm hp gt hi hn.symm
  have hh : (H:ZMod p)*z-K≠0 := by
    intro e
    rw [e,mul_zero,add_zero] at hx
    exact mul_ne_zero h2 hb hx
  have hm : (m:ZMod p)≠0 := by intro e;simp [e,h3] at hv
  have ht := (mul_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hh)).resolve_left hm
  rw [ht] at he
  have eq : (C:ZMod p)=D*z := by linear_combination -he
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [eq]
  linear_combination (D:ZMod p)^3*hv

#print axioms Chart.identity
#print axioms Chart.restrict
#print axioms Chart.nonzero

end ThreeCubesResearch.CRSplit
