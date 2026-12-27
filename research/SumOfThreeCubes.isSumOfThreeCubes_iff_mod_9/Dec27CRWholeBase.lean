import Dec27CRSplitPrime

/-! A prime input for the wholly split residual m²z³−b. -/

namespace ThreeCubesResearch.CRSplit.Whole

structure Base (m b : ℤ) : Prop where
  pos : 0<m
  nz : b≠0
  cop : IsCoprime m b
  em : m^2-b ≡ 1 [ZMOD 3]

variable {m b u H K B : ℤ}

theorem Base.residual_mod (f : Base m b) (hk : K ≡ 1 [ZMOD 3]) (hh : H ≡ 1 [ZMOD 3]) :
    m^2*K^3-b*H^3 ≡ 1 [ZMOD 3] := by
  apply Int.ModEq.trans _ f.em
  simpa using ((hk.pow 3).mul_left (m^2)).sub ((hh.pow 3).mul_left b)

theorem Base.three (f : Base m b) : IsCoprime (m^2-b) 3 := by
  obtain ⟨k,hk⟩ := f.em.dvd
  exact ⟨1,k,by linear_combination -hk⟩

theorem Base.cop_m (f : Base m b) : IsCoprime (m^2-b) m := by
  obtain ⟨x,y,e⟩ := f.cop
  exact ⟨-y,x+y*m,by linear_combination e⟩

theorem Base.cop_b (f : Base m b) : IsCoprime (m^2-b) b := by
  obtain ⟨x,y,e⟩ := f.cop.pow_left (m:=2)
  exact ⟨x,x+y,by linear_combination e⟩

theorem Base.cop_other (f : Base m b) : IsCoprime (m^2-b) (m^2+8*b) := by
  obtain ⟨x,y,e⟩ := (f.three.pow_right (n:=2)).mul_right f.cop_b
  exact ⟨x-y,y,by linear_combination e⟩

theorem Base.other_ne (f : Base m b) : m^2+8*b≠0 := by
  have h := f.em
  unfold Int.ModEq at h
  omega

/-- Both factors in the prescribed multiple are nonzero. The congruence
in Base also rules out m²=b. -/
theorem Base.prime_input (f : Base m b) :
    ∃ p : ℕ, p.Prime ∧ ∃ u : ℤ, b∣u ∧ (m^2+8*b)∣u ∧
      0<u ∧ u<p ∧ m<p ∧ 3<p ∧ (p:ℤ)=m^2+3*m*u-b := by
  have hm := f.pos
  let w := b*(m^2+8*b)
  let d := 3*m*w^2
  have nw : w ≠ 0 := mul_ne_zero f.nz f.other_ne
  have hd : 0<d := by unfold d;positivity
  have e : (d.natAbs:ℤ)=d := by rw [Int.natCast_natAbs,abs_of_pos hd]
  have hc : IsCoprime (m^2-b) (d.natAbs:ℤ) := by
    rw [e]
    exact (f.three.mul_right f.cop_m).mul_right (f.cop_b.mul_right f.cop_other).pow_right
  obtain ⟨p,gt,hp,he⟩ := Nat.forall_exists_prime_gt_and_zmodEq (m^2+|b|+10).natAbs
    (by omega) hc
  rw [e] at he
  obtain ⟨a,ha⟩ := he.symm.dvd
  let u := w^2*a
  have hh : (p:ℤ)=m^2+3*m*u-b := by unfold u;unfold d at ha;linear_combination ha
  have hn : m^2+|b|+10 < (p:ℤ) := by omega
  have hu : 0<u := by
    by_contra! bad
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hm.le bad,neg_le_abs b]
  have := sq_nonneg m
  have hab := abs_nonneg b
  have dw : w∣u := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  refine ⟨p,hp,u,dvd_trans (dvd_mul_right _ _) dw,dvd_trans (dvd_mul_left _ _) dw,
    hu,?_,?_,by omega,hh⟩
  · nlinarith [mul_nonneg (show 0≤m-1 by omega) hu.le,le_abs_self b]
  · nlinarith [sq_nonneg (m-1),abs_nonneg b]

theorem seed_norm (hh : H=m^2+3*m*u-b) (hk : K=H+3*u^2) :
    4*(m^2*K^3-b*H^3) = (H*(H+m^2-b))^2 + 3*(m*u*(H+2*K))^2 := by
  subst K H
  ring

theorem seed_inert {F : Type*} [Field F] {m b u H K : F}
    (h2 : (2:F)≠0) (h3 : (3:F)≠0) (hH : H≠0)
    (hm : m≠0) (hu : m^2+8*b=0 → u=0)
    (hh : H=m^2+3*m*u-b) (hk : K=H+3*u^2)
    (hx : H*(H+m^2-b)=0) (hy : m*u*(H+2*K)=0) : False := by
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

#print axioms Base.prime_input
#print axioms seed_norm
#print axioms seed_inert

end ThreeCubesResearch.CRSplit.Whole
