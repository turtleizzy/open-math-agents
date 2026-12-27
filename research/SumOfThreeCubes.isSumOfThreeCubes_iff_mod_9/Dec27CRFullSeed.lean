import Dec27CRFullPrime

/-! Splitness of the normalized rational seed with an arbitrary numerator h. -/

namespace ThreeCubesResearch.CRSplit.Full
open Whole

variable {b h u H K B : ℤ} {d : ℕ}

theorem norm_identity (hh : H=h^3+3*h^2*u-b) (hk : K=h*H+3*h^2*u^2) :
    4*(K^3-b*H^3) = (H*(H+h^3-b))^2 + 3*(h*u*(h*H+2*K))^2 := by
  subst K H
  ring

theorem no_inert {F : Type*} [Field F] {h b u H K : F}
    (h2 : (2:F)≠0) (h3 : (3:F)≠0) (hH : H≠0)
    (hn : h≠0) (hu : h^3+8*b=0 → u=0)
    (hh : H=h^3+3*h^2*u-b) (hk : K=h*H+3*h^2*u^2)
    (hx : H*(H+h^3-b)=0) (hy : h*u*(h*H+2*K)=0) : False := by
  have ex := (mul_eq_zero.mp hx).resolve_left hH
  have hnu : u≠0 := by
    rintro rfl
    exact mul_ne_zero h2 hH (by linear_combination ex+hh)
  have ey := (mul_eq_zero.mp hy).resolve_left (mul_ne_zero hn hnu)
  have he : H+2*h*u^2=0 := (mul_eq_zero.mp
    (show 3*h*(H+2*h*u^2)=0 by linear_combination ey-2*hk)).resolve_left (mul_ne_zero h3 hn)
  have hs : 3*h+4*u=0 := (mul_eq_zero.mp
    (show h*u*(3*h+4*u)=0 by linear_combination 2*he-ex-hh)).resolve_left (mul_ne_zero hn hnu)
  apply hnu
  apply hu
  linear_combination h*(3*h-4*u)*hs-8*(ex-he)

theorem odd (hh : H=h^3+3*h^2*u-b) (hk : K=h*H+3*h^2*u^2)
    (hs : Split H) : ¬((2:ℕ):ℤ)∣K^3-b*H^3 := by
  have h₀ : ∀ h u b : ZMod 2, h^3+3*h^2*u-b=1 →
      (h*1+3*h^2*u^2)^3-b*1^3≠0 := by decide +kernel
  have t := Split.at_two hs
  have e := congrArg (fun x : ℤ => (x:ZMod 2)) hh.symm
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,hk]
  push_cast at e ⊢
  rw [t] at e ⊢
  exact h₀ _ _ _ e

theorem split_seed (hu : (h^3+8*b)∣u) (hh : H=h^3+3*h^2*u-b)
    (hk : K=h*H+3*h^2*u^2) (hs : Split H)
    (he : H ≡ 1 [ZMOD 3]) (ke : K^3-b ≡ 1 [ZMOD 3])
    (hc : IsCoprime (K^3-b*H^3) K) :
    Split (K^3-b*H^3) := by
  intro p pp d
  have gt : 3<p := by
    have := pp.two_le
    by_contra! hl
    interval_cases p
    · exact odd hh hk hs d
    · have e : K^3-b*H^3 ≡ 1 [ZMOD 3] := by
        apply Int.ModEq.trans _ ke
        simpa using ((he.pow 3).mul_left b).sub_left (K^3)
      unfold Int.ModEq at e
      omega
  by_contra bad
  have hi : p%3=2 := by
    have h : ¬3 ∣ p := by
      intro hd
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp hd
      omega
    omega
  have : Fact p.Prime := ⟨pp⟩
  have nh : (H:ZMod p)≠0 := cast_ne (fun x => bad (hs p pp x))
  obtain ⟨h2,h3⟩ := prime_two_three pp gt
  have nd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr d
  have norm := congrArg (fun x : ℤ => (x:ZMod p)) (norm_identity hh hk)
  push_cast at nd norm
  have dh : h∣K := ⟨H+3*h*u^2,by linear_combination hk⟩
  have nm := unit_of_coprime pp (hc.of_isCoprime_of_dvd_right dh) d
  rw [nd,mul_zero] at norm
  obtain ⟨hx,hy⟩ := inert_norm pp gt hi norm.symm
  obtain ⟨q,hq⟩ := hu
  exact no_inert h2 h3 nh nm
    (fun e => by
      have t := congrArg (fun x : ℤ => (x:ZMod p)) hq
      push_cast at t
      rw [t,e,zero_mul])
    (by simpa using congrArg (fun x : ℤ => (x:ZMod p)) hh)
    (by simpa using congrArg (fun x : ℤ => (x:ZMod p)) hk) hx hy

theorem cp_congr {x y N : ℤ} (e : x ≡ y [ZMOD N]) (h : IsCoprime y N) :
    IsCoprime x N := by
  obtain ⟨v,w,h⟩ := h
  obtain ⟨a,ha⟩ := e.dvd
  exact ⟨v,w+v*a,by linear_combination h-v*ha⟩

#print axioms split_seed
#print axioms cp_congr

end ThreeCubesResearch.CRSplit.Full
