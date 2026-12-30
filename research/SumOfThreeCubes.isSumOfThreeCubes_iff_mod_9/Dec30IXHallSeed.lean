import Dec30IXHallNormGrowth
import Dec30IXHallHensel

/-! Fixed support and arbitrarily large parameters, at any allowed precision. -/
namespace ThreeCubesResearch.IX.Hall

set_option maxHeartbeats 1000000

structure Seed (n A L : ℤ) : Prop where
  Apos : 0 < A
  Aone : A ≡ 1 [ZMOD 3]
  Lpos : 0 < L
  Leven : 2 ∣ L
  Lone : L ≡ 1 [ZMOD 3]
  avoid : ∀ w : ℤ, w ≡ 1 [ZMOD 3*L] → IsCoprime w (4*n*bad)
  start : ∃ b : ℤ, State n A L b 1

private theorem choose_support {r : ℤ} (hr : r ≠ 0) :
    ∃ L : ℤ, 0 < L ∧ 2 ∣ L ∧ L ≡ 1 [ZMOD 3] ∧
      ∀ w : ℤ, w ≡ 1 [ZMOD 3*L] → IsCoprime w r := by
  obtain ⟨k,m,h3,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Int.natAbs_ne_zero.mpr hr) 3 (by decide)
  have h : |r| = (3:ℤ)^k * m := by
    have eq := congrArg (fun z : ℕ => (z:ℤ)) e
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.natCast_natAbs] using eq
  have hm : 0 < (m:ℤ) := by omega
  refine ⟨(2*m)^2,by positivity,⟨2*m^2,by ring⟩,?_,?_⟩
  · rcases show (2:ℤ)*m ≡ 1 [ZMOD 3] ∨ (2:ℤ)*m ≡ 2 [ZMOD 3] by
      unfold Int.ModEq; omega with a|a
    · exact (a.pow 2).trans (by decide)
    · exact (a.pow 2).trans (by decide)
  · intro w hw
    have p := (transport hw isCoprime_one_right).symm
    have q := p.of_mul_right_right
    rw [show (2*(m:ℤ))^2 = m * (4*m) by ring] at q
    rw [← IsCoprime.abs_right_iff, h]
    exact p.of_mul_right_left.pow_right.mul_right q.of_mul_right_left

private theorem norm_one {n b : ℤ} (hn : 3 ∣ n) (hb : b ≡ 1 [ZMOD 6]) :
    R (4*n) (b^6) ≡ 1 [ZMOD 3] := by
  have m := (dvd_mul_of_dvd_right hn 4).modEq_zero_int
  have h := modR m ((hb.of_dvd (by decide : (3:ℤ) ∣ 6)).pow 6)
  exact h.trans (by decide)

theorem seeds {n : ℤ} (hne : n ≠ 0) (hn : 3 ∣ n) : ∃ A L : ℤ, Seed n A L := by
  obtain ⟨L,hp,h2,h3,ha⟩ := choose_support (show 4*n*bad ≠ 0
    from mul_ne_zero (mul_ne_zero (by decide) hne) bad_pos.ne')
  let b := 6000*|4*n|+1
  have hb : b ≡ 1 [ZMOD 6] := Int.modEq_iff_dvd.mpr ⟨-1000*|4*n|,by unfold b;ring⟩
  have hb1 : 0 < b := by unfold b; positivity
  have hb2 : b ≤ b^6 := by
    calc
      b = b^1 := by ring
      _ ≤ b^6 := by gcongr; omega
  have hb3 : 1000*|4*n| ≤ b^6 := by unfold b at hb2 ⊢; have := abs_nonneg (4*n); omega
  have ap : 0 < R (4*n) (b^6) := lt_of_lt_of_le (by positivity) (norm_bound hb3).1
  exact ⟨_,L,ap,norm_one hn hb,hp,h2,h3,ha,b,hb,Int.ModEq.refl _,(mul_one _).symm⟩

variable {n A L : ℤ}

private theorem ninth {b : ℤ} (h : b ≡ 1 [ZMOD 6]) : b^6 ≡ 1 [ZMOD 9] := by
  obtain ⟨z,e⟩ := h.symm.dvd
  rw [show b=1+6*z by omega]
  exact Int.modEq_iff_dvd.mpr
    ⟨-4*z-60*z^2-480*z^3-2160*z^4-5184*z^5-5184*z^6,by ring⟩

private theorem Seed.deep (s : Seed n A L) (hn : n ≡ 6 [ZMOD 9]) (k : ℕ) :
    ∃ b w : ℤ, State n A L b w ∧ 9*3^k ∣ w^6 - 13*b^6 - 4*n := by
  induction k with
  | zero =>
    obtain ⟨b,hb⟩ := s.start
    refine ⟨b,1,hb,?_⟩
    have e := ((Int.ModEq.refl ((1:ℤ)^6)).sub ((ninth hb.coeff).mul_left 13)).sub
      (hn.mul_left 4)
    rw [pow_zero,mul_one]
    exact e.dvd_iff.mpr (by decide)
  | succ k ih =>
    obtain ⟨b,w,h,hf⟩ := ih
    rw [pow_succ']
    exact h.lift_digit s.Leven s.Aone s.Lone (3^k) hf

theorem Seed.progression (s : Seed n A L) (hn : 3 ∣ n)
    {k : ℕ} (hk : k = 0 ∨ n ≡ 6 [ZMOD 9]) (Z : ℤ) :
    ∃ b w : ℤ, Z < b ∧ State n A L b w ∧ 3*3^k ∣ w^6 - 13*b^6 - 4*n := by
  rcases hk with h|h
  · subst k
    obtain ⟨b,hb⟩ := s.start
    have j : 3*3^0 ∣ (1:ℤ)^6 - 13*b^6 - 4*n := by
      have e := ((Int.ModEq.refl ((1:ℤ)^6)).sub
        (((ninth hb.coeff).of_dvd (by decide : (3:ℤ) ∣ 9)).mul_left 13)).sub
        (hn.modEq_zero_int.mul_left 4)
      rw [pow_zero,mul_one]
      exact e.dvd_iff.mpr (by decide)
    exact hb.large s.Leven s.Apos s.Lpos (by decide : (0:ℤ) < 3^0) j Z
  · obtain ⟨b,w,hb,hf⟩ := s.deep h k
    exact hb.large s.Leven s.Apos s.Lpos (by positivity : (0:ℤ) < 3^k)
      (dvd_trans (show 3*3^k ∣ (9:ℤ)*3^k from ⟨3,by ring⟩) hf) Z

#print axioms seeds
#print axioms Seed.progression

end ThreeCubesResearch.IX.Hall
