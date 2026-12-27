import Dec27CRWholeBase

/-! A split seed coprime to every prime of the original level. -/

namespace ThreeCubesResearch.CRSplit.Whole

structure Seed (m b H K B : ℤ) : Prop where
  f : Base m b
  hpos : 0<H
  kpos : 0<K
  bpos : 0<B
  e : B=m^2*K^3-b*H^3
  hmod : H ≡ 1 [ZMOD 3]
  kmod : K ≡ 1 [ZMOD 3]
  cop : IsCoprime H (m*K)
  copB : IsCoprime B (m*K)
  hs : Split H
  bs : Split B

variable {m b u H K B : ℤ}

theorem cop_residual (hc : IsCoprime H (m*K)) (e : B=m^2*K^3-b*H^3) :
    IsCoprime H B := by
  obtain ⟨x,y,h⟩ := hc.pow_right (n:=3)
  exact ⟨x+b*m*y*H^2,m*y,by linear_combination h + m*y*e⟩

theorem unit_of_coprime {x y : ℤ} {p : ℕ} (hp : p.Prime)
    (c : IsCoprime x y) (d : (p:ℤ)∣x) : (y:ZMod p)≠0 :=
  cast_ne (fun h => (Nat.prime_iff_prime_int.mp hp).not_isUnit
    ((c.of_isCoprime_of_dvd_left d).isUnit_of_dvd h))

theorem Split.at_two (s : Split H) : (H:ZMod 2)=1 := by
  have h : (H:ZMod 2)≠0 := cast_ne (fun d => by
    have := s 2 Nat.prime_two d
    omega)
  exact (by decide : ∀ x : ZMod 2, x≠0 → x=1) _ h

theorem odd_input (hh : H=m^2+3*m*u-b) (hk : K=H+3*u^2)
    (hs : Split H) : ¬((2:ℕ):ℤ)∣m^2*K^3-b*H^3 := by
  have h : ∀ m u b : ZMod 2, m^2+3*m*u-b=1 →
      m^2*(1+3*u^2)^3-b*1^3≠0 := by decide +kernel
  have t := Split.at_two hs
  have e := congrArg (fun x : ℤ => (x:ZMod 2)) hh.symm
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,hk]
  push_cast at e ⊢
  rw [t] at e ⊢
  exact h _ _ _ e

theorem split_input (f : Base m b) (hu : (m^2+8*b)∣u)
    (hh : H=m^2+3*m*u-b) (hk : K=H+3*u^2)
    (hs : Split H) (he : H ≡ 1 [ZMOD 3]) (ke : K ≡ 1 [ZMOD 3])
    (hc : IsCoprime (m^2*K^3-b*H^3) (m*K)) :
    Split (m^2*K^3-b*H^3) := by
  intro p pp d
  have gt : 3<p := by
    have := pp.two_le
    by_contra! hl
    interval_cases p
    · exact odd_input hh hk hs d
    · have e := f.residual_mod ke he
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
  have nm := unit_of_coprime pp hc.of_mul_right_left d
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

theorem Base.find_seed (f : Base m b) : ∃ H K B, Seed m b H K B := by
  have hm := f.pos
  obtain ⟨p,hp,u,bu,hu,up,ul,ml,gt,hh⟩ := f.prime_input
  let H := (p:ℤ)
  let K := H+3*u^2
  have hk : K=H+3*u^2 := rfl
  have pos : 0<H := by unfold H;omega
  have kp : 0<K := by unfold K;positivity
  have he : H ≡ 1 [ZMOD 3] := by
    have h := f.em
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
  have cp (v : ℤ) (vp : 0<v) (vl : v<H) : IsCoprime H v := by
    unfold H at *
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hp.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hc : IsCoprime H (m*K) := by
    apply (cp m hm ml).mul_right
    obtain ⟨x,y,e⟩ := hs.three.mul_right ((cp u up ul).pow_right (n:=2))
    exact ⟨x-y,y,by unfold K;linear_combination e⟩
  have kb : IsCoprime K b := by
    obtain ⟨c,hc⟩ := bu
    obtain ⟨x,y,e⟩ := f.cop.pow_left (m:=2)
    exact ⟨x,y+x*(1-3*c*(m+u)),by
      linear_combination e+x*hk+x*hh+3*x*(m+u)*hc⟩
  have cb : IsCoprime (m^2*K^3-b*H^3) (m*K) := by
    obtain ⟨x,y,e⟩ := (f.cop.mul_left kb).mul_right (hc.symm.pow_right (n:=3))
    exact ⟨-y,x+y*m*K^2,by linear_combination e⟩
  have bp : 0<m^2*K^3-b*H^3 := by
    have hn : 0 < (H*(H+m^2-b))^2 + 3*(m*u*(H+2*K))^2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
    rw [←seed_norm hh hk] at hn
    change 0 < 4*(m^2*K^3-b*H^3) at hn
    omega
  exact ⟨H,K,_,f,pos,kp,bp,rfl,he,ke,hc,cb,hs,split_input f hu hh hk hs he ke cb⟩

#print axioms Base.find_seed

end ThreeCubesResearch.CRSplit.Whole
