import Dec27CRWholeChart

/-! Confinement of all inert prime factors of the variable residual. -/

namespace ThreeCubesResearch.CRSplit.Whole

variable {m b H K B C D t z : ℤ}

theorem Base.unit (f : Base m b) {p : ℕ} (hp : p.Prime) {x : ZMod p}
    (e : (m:ZMod p)^2*x^3-b=0) : (m:ZMod p)≠0 := by
  intro h
  have ne := unit_of_coprime hp f.cop ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
  simp [h,ne] at e

theorem Chart.mod_CD (c : Chart m b H K B C D t z) :
    C ≡ 1 [ZMOD 3] ∧ D ≡ 1 [ZMOD 3] := by
  have hb : B ≡ 1 [ZMOD 3] := by
    rw [c.s.e]
    exact c.s.f.residual_mod c.s.kmod c.s.hmod
  have h2 := hb.mul c.s.hmod
  norm_num at h2
  constructor
  · have e : C ≡ m^2+8*b [ZMOD 3] := by
      rw [c.ce,mul_assoc (8*b)]
      simpa using ((c.s.kmod.pow 4).mul_left (m^2)).add
        ((c.s.kmod.mul (c.s.hmod.pow 3)).mul_left (8*b))
    have h := c.s.f.em
    unfold Int.ModEq at e h ⊢
    omega
  · rw [c.de]
    unfold Int.ModEq at h2 ⊢
    omega

theorem Chart.mod_z (c : Chart m b H K B C D t z) :
    z ≡ 1 [ZMOD 3] := by
  obtain ⟨hc,hd⟩ := c.mod_CD
  have h := hd.mul_right z
  rw [one_mul,c.e] at h
  unfold Int.ModEq at *
  omega

theorem Chart.mod_residual (c : Chart m b H K B C D t z) :
    m^2*z^3-b ≡ 1 [ZMOD 3] := by
  simpa using c.s.f.residual_mod c.mod_z (Int.ModEq.refl (1:ℤ))

theorem Chart.nonzero (c : Chart m b H K B C D t z) : m^2*C^3-b*D^3≠0 := by
  have h := c.s.f.residual_mod c.mod_CD.1 c.mod_CD.2
  unfold Int.ModEq at h
  omega

theorem Chart.identity (c : Chart m b H K B C D t z) :
    4*B*H^3*(m^2*z^3-b) =
      (2*B+3*m^2*K^2*(H*z-K))^2+3*(m*t*(H*z-K))^2 := by
  linear_combination m^2*(H*z-K)^2*(c.e-z*c.de+c.ce)+
    4*(-B+2*K*m^2*(H*z-K)^2)*c.s.e

theorem Chart.restrict (c : Chart m b H K B C D t z)
    {p : ℕ} (hp : p.Prime) (bad : p%3≠1) (hd : (p:ℤ)∣m^2*z^3-b) :
    (p:ℤ)∣m^2*C^3-b*D^3 := by
  have gt : 3<p := by
    have := hp.two_le
    by_contra! hl
    interval_cases p
    · have h := c.parity
      omega
    · have h := c.mod_residual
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
  obtain ⟨h2,_⟩ := prime_two_three hp gt
  have hb : (B:ZMod p)≠0 := cast_ne (fun d => bad (c.s.bs p hp d))
  obtain ⟨hx,hy⟩ := inert_norm hp gt hi hn.symm
  have hh : (H:ZMod p)*z-K≠0 := by
    intro e
    rw [e,mul_zero,add_zero] at hx
    exact mul_ne_zero h2 hb hx
  have hm := c.s.f.unit hp hv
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

end ThreeCubesResearch.CRSplit.Whole
