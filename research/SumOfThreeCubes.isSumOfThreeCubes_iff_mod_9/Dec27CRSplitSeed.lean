import Dec27CRSplitPrime

/-! Rational starting values for the split residual parameter. -/

namespace ThreeCubesResearch.CRSplit

/-- The homogenized residual, with a removable common factor already extracted. -/
structure Seed (m H K B : ℤ) : Prop where
  hpos : 0 < H
  kpos : 0 < K
  bpos : 0 < B
  e : B=m^2*K^3-3*H^3
  hmod : H ≡ 1 [ZMOD 3]
  kmod : K ≡ 1 [ZMOD 3]
  pair : 2 ∣ m*K
  cop : IsCoprime H (m*K)
  hs : Split H
  bs : Split B

variable {m u H K B : ℤ}

theorem square_mod (hm : ¬3 ∣ m) : m^2 ≡ 1 [ZMOD 3] := by
  have e : m ≡ 1 [ZMOD 3] ∨ m ≡ -1 [ZMOD 3] := by unfold Int.ModEq;omega
  rcases e with h|h
  · simpa using h.pow 2
  · simpa using h.pow 2

theorem prime_input (hm : 0<m) (h3 : ¬3 ∣ m) :
    ∃ p : ℕ, p.Prime ∧ ∃ u : ℤ, (m^2+24)∣u ∧ 0<u ∧ u<p ∧ m<p ∧ 3<p ∧
      (p:ℤ)=m^2+3*m*u-3 := by
  obtain ⟨j,hj⟩ := (square_mod h3).symm.dvd
  have h : IsCoprime (m^2-3) 3 := ⟨1,1-j,by linear_combination hj⟩
  have g : IsCoprime (m^2-3) m := ⟨j,m*(1-j),by linear_combination hj⟩
  have l : IsCoprime (m^2-3) (m^2+24) := by
    obtain ⟨x,y,e⟩ := h.pow_right (n:=3)
    exact ⟨x-y,y,by linear_combination e⟩
  let d := 3*m*(m^2+24)
  have hd : 0<d := by unfold d;positivity
  have e : (d.natAbs:ℤ)=d := by rw [Int.natCast_natAbs,abs_of_pos hd]
  have hc : IsCoprime (m^2-3) (d.natAbs:ℤ) := by
    rw [e]
    exact (h.mul_right g).mul_right l
  obtain ⟨p,gt,hp,he⟩ := Nat.forall_exists_prime_gt_and_zmodEq (m^2+10).natAbs
    (by omega) hc
  rw [e] at he
  obtain ⟨a,ha⟩ := he.symm.dvd
  let u := (m^2+24)*a
  have hh : (p:ℤ)=m^2+3*m*u-3 := by unfold u;unfold d at ha;linear_combination ha
  have hn : m^2+10 < (p:ℤ) := by omega
  have hu : 0<u := by
    by_contra! bad
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hm.le bad]
  have := sq_nonneg m
  refine ⟨p,hp,u,⟨a,rfl⟩,hu,?_,?_,by omega,hh⟩
  · nlinarith [mul_nonneg (show 0≤m-1 by omega) hu.le]
  · nlinarith [sq_nonneg (m-1)]

theorem seed_norm (hh : H=m^2+3*m*u-3) (hk : K=H+3*u^2) :
    4*(m^2*K^3-3*H^3) = (H*(H+m^2-3))^2 + 3*(m*u*(H+2*K))^2 := by
  subst K H
  ring

theorem seed_inert {F : Type*} [Field F] {m u H K : F}
    (h2 : (2:F)≠0) (h3 : (3:F)≠0) (hH : H≠0)
    (hm : m≠0) (hu : m^2+24=0 → u=0)
    (hh : H=m^2+3*m*u-3) (hk : K=H+3*u^2)
    (hx : H*(H+m^2-3)=0) (hy : m*u*(H+2*K)=0) : False := by
  have ex := (mul_eq_zero.mp hx).resolve_left hH
  have hnu : u≠0 := by
    rintro rfl
    exact mul_ne_zero h2 hH (by linear_combination ex+hh)
  have ey := (mul_eq_zero.mp hy).resolve_left (mul_ne_zero hm hnu)
  have he : H+2*u^2=0 :=
    (mul_eq_zero.mp (show 3*(H+2*u^2)=0 by linear_combination ey-2*hk)).resolve_left h3
  have hs : 3*m+4*u=0 :=
    (mul_eq_zero.mp (show u*(3*m+4*u)=0 by linear_combination 2*he-ex-hh)).resolve_left hnu
  apply hnu
  apply hu
  linear_combination (3*m-4*u)*hs-8*(ex-he)

theorem residual_mod (h3 : ¬3 ∣ m) (hk : K ≡ 1 [ZMOD 3]) (H : ℤ) :
    m^2*K^3-3*H^3 ≡ 1 [ZMOD 3] := by
  have he := (square_mod h3).mul (hk.pow 3)
  norm_num at he
  exact (show m^2*K^3-3*H^3 ≡ m^2*K^3 [ZMOD 3] by unfold Int.ModEq;omega).trans he

theorem no_two (hs : Split H) (hk : 2 ∣ m*K) : ¬2 ∣ m^2*K^3-3*H^3 := by
  have h : ¬2 ∣ H := by
    intro d
    have := hs 2 Nat.prime_two (by exact_mod_cast d)
    omega
  obtain ⟨v,hv⟩ := hk
  have e : m^2*K^3=4*(v^2*K) := by rw [show m^2*K^3=(m*K)^2*K by ring,hv];ring
  obtain ⟨b,hb⟩ : (2:ℤ) ∣ H-1 := by omega
  have t : H^3 = 1+2*(b*(H^2+H+1)) := by linear_combination (H^2+H+1)*hb
  rw [e,t]
  omega

theorem cop_residual (hc : IsCoprime H (m*K)) (e : B=m^2*K^3-3*H^3) :
    IsCoprime H B := by
  obtain ⟨x,y,h⟩ := hc.pow_right (n:=3)
  exact ⟨x+3*m*y*H^2,m*y,by linear_combination h + m*y*e⟩

theorem Seed.copB (s : Seed m H K B) : IsCoprime B (m*K) := by
  obtain ⟨x,y,h⟩ := s.bs.three.mul_right ((cop_residual s.cop s.e).symm.pow_right (n:=3))
  exact ⟨x-y,m*K^2*y,by linear_combination h - y*s.e⟩

theorem split_input (h3 : ¬3 ∣ m) (hu : (m^2+24)∣u)
    (hh : H=m^2+3*m*u-3) (hk : K=H+3*u^2)
    (hs : Split H) (hp : 2 ∣ m*K) (ke : K ≡ 1 [ZMOD 3]) :
    Split (m^2*K^3-3*H^3) := by
  intro p pp d
  have gt : 3<p := by
    have := pp.two_le
    by_contra! hl
    interval_cases p
    · exact no_two hs hp (by exact_mod_cast d)
    · have e := residual_mod h3 ke H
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
  have norm := congrArg (fun x : ℤ => (x:ZMod p)) (seed_norm hh hk)
  push_cast at nd norm
  have nm : (m:ZMod p)≠0 := by
    intro e
    apply mul_ne_zero h3 (pow_ne_zero 3 nh)
    rw [e] at nd
    linear_combination -nd
  rw [nd,mul_zero] at norm
  obtain ⟨hx,hy⟩ := inert_norm pp gt hi norm.symm
  obtain ⟨q,hq⟩ := hu
  exact seed_inert h2 h3 nh nm
    (fun e => by
      have t := congrArg (fun x : ℤ => (x:ZMod p)) hq
      push_cast at t
      rw [t,e,zero_mul])
    (by simpa using congrArg (fun x : ℤ => (x:ZMod p)) hh)
    (by simpa using congrArg (fun x : ℤ => (x:ZMod p)) hk) hx hy

theorem find_seed (hm : 0<m) (h3 : ¬3 ∣ m) : ∃ H K B, Seed m H K B := by
  obtain ⟨p,hp,u,hu,up,ul,ml,gt,hh⟩ := prime_input hm h3
  let H := (p:ℤ)
  let K := H+3*u^2
  have hk : K=H+3*u^2 := rfl
  have pos : 0<H := by unfold H;omega
  have kp : 0<K := by unfold K;positivity
  have he : H ≡ 1 [ZMOD 3] := by
    have h := square_mod h3
    rw [mul_assoc] at hh
    unfold Int.ModEq at h ⊢
    unfold H
    omega
  have ke : K ≡ 1 [ZMOD 3] := by unfold Int.ModEq at he ⊢;unfold K;omega
  have hs : Split H := by
    intro q hq d
    have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (by unfold H at d;exact_mod_cast d)
    unfold Int.ModEq H at he
    omega
  have hp2 : 2 ∣ m*K := by
    have h : (H:ZMod 2)≠0 := cast_ne (by
      intro d
      have := hs 2 Nat.prime_two d
      omega)
    have t : ∀ m u : ZMod 2, m^2+3*m*u-3≠0 → m*(m^2+3*m*u-3+3*u^2)=0 := by decide
    have e : H=m^2+3*m*u-3 := hh
    rw [e] at h
    push_cast at h
    have hz : ((2:ℕ):ℤ) ∣ m*K := by
      rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,hk,e]
      push_cast
      exact t _ _ h
    exact_mod_cast hz
  have cp (v : ℤ) (vp : 0<v) (vl : v<H) : IsCoprime H v := by
    unfold H at *
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hp.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hc : IsCoprime H (m*K) := by
    apply (cp m hm ml).mul_right
    obtain ⟨x,y,e⟩ := hs.three.mul_right ((cp u up ul).pow_right (n:=2))
    exact ⟨x-y,y,by unfold K;linear_combination e⟩
  have bp : 0<m^2*K^3-3*H^3 := by
    have hn : 0 < (H*(H+m^2-3))^2 + 3*(m*u*(H+2*K))^2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
    rw [←seed_norm hh hk] at hn
    change 0 < 4*(m^2*K^3-3*H^3) at hn
    omega
  exact ⟨H,K,_,pos,kp,bp,rfl,he,ke,hp2,hc,hs,split_input h3 hu hh hk hs hp2 ke⟩

#print axioms find_seed
#print axioms Seed.copB

end ThreeCubesResearch.CRSplit
