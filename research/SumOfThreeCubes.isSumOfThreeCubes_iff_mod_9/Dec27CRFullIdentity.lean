import Dec27CRFullChart

/-! The normalized seed allows all three residue classes at three. -/

namespace ThreeCubesResearch.CRSplit.Full
open Whole

variable {b H K B C D t z : ℤ}

theorem Chart.mod_CD (c : Chart b H K B C D t z) :
    C ≡ K [ZMOD 3] ∧ D ≡ 1 [ZMOD 3] := by
  have hb : B ≡ 1 [ZMOD 3] := by
    rw [c.s.e]
    apply Int.ModEq.trans _ c.s.kmod
    simpa using ((c.s.hmod.pow 3).mul_left b).sub_left (K^3)
  have h2 := hb.mul c.s.hmod
  norm_num at h2
  constructor
  · apply Int.ModEq.trans _ (show B*K ≡ K [ZMOD 3] by simpa using hb.mul_right K)
    exact Int.modEq_iff_dvd.mpr ⟨-3*b*K*H^3,by linear_combination K*c.s.e-c.ce⟩
  · rw [c.de]
    unfold Int.ModEq at h2 ⊢
    omega

theorem Chart.mod_z (c : Chart b H K B C D t z) : z ≡ K [ZMOD 3] := by
  obtain ⟨hc,hd⟩ := c.mod_CD
  have h := hd.mul_right z
  rw [one_mul,c.e] at h
  unfold Int.ModEq at *
  omega

theorem Chart.mod_residual (c : Chart b H K B C D t z) :
    z^3-b ≡ 1 [ZMOD 3] := ((c.mod_z.pow 3).sub_right b).trans c.s.kmod

theorem Chart.nonzero (c : Chart b H K B C D t z) : C^3-b*D^3≠0 := by
  have he : C^3-b*D^3 ≡ K^3-b [ZMOD 3] := by
    simpa using (c.mod_CD.1.pow 3).sub ((c.mod_CD.2.pow 3).mul_left b)
  have h := he.trans c.s.kmod
  unfold Int.ModEq at h
  omega

theorem Chart.four (c : Chart b H K B C D t z) (odd : b%2=1) : 4∣z := by
  have he : 2∣K := by
    have h := congrArg (fun x : ℤ => (x:ZMod 2)) c.s.e
    have h₀ : (b:ZMod 2)=1 := by
      have hb : b ≡ 1 [ZMOD ((2:ℕ):ℤ)] := odd
      simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr hb
    push_cast at h
    rw [Split.at_two c.s.bs,Split.at_two c.s.hs,h₀] at h
    have h' : (K:ZMod 2)=0 :=
      (by decide : ∀ x : ZMod 2, 1=x^3-1*1^3 → x=0) _ h
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'
  obtain ⟨q,hq⟩ := he
  obtain ⟨j,hj⟩ := c.t4.dvd
  have ht : t=4*(q^2+j) := by linear_combination hj+(K+2*q)*hq
  have cp : IsCoprime (4:ℤ) (B*H) := by
    simpa using (c.s.bs.mul c.s.hs).two.symm.pow_left (m:=2)
  apply cp.dvd_of_dvd_mul_left
  refine ⟨q^4+b*q*H^3+3*(q^2+j)^2,?_⟩
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination c.e-z*c.de+c.ce+3*(t+4*(q^2+j))*ht+
    (K^3+2*q*K^2+4*q^2*K+8*q^3+8*b*H^3)*hq

theorem Chart.identity (c : Chart b H K B C D t z) :
    4*B*H^3*(z^3-b) =
      (2*B+3*K^2*(H*z-K))^2+3*(t*(H*z-K))^2 := by
  linear_combination (H*z-K)^2*(c.e-z*c.de+c.ce)+
    4*(-B+2*K*(H*z-K)^2)*c.s.e

theorem Chart.restrict (c : Chart b H K B C D t z)
    {p : ℕ} (hp : p.Prime) (bad : p%3≠1) (hd : (p:ℤ)∣z^3-b) :
    (p:ℤ)∣C^3-b*D^3 := by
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
  have ht := (mul_eq_zero.mp hy).resolve_right hh
  rw [ht] at he
  have eq : (C:ZMod p)=D*z := by linear_combination -he
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [eq]
  linear_combination (D:ZMod p)^3*hv

#print axioms Chart.identity
#print axioms Chart.restrict
#print axioms Chart.nonzero

end ThreeCubesResearch.CRSplit.Full
