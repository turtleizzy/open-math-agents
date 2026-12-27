import Dec26CuspSufficient

/-! Local solubility along an unbounded progression of signed primes. -/
namespace ThreeCubesResearch.CuspIndex
open QuadraticIntegralPairFibers

variable {n s : ℤ} {p : ℕ}

private theorem root_inert (hp : p.Prime) (hp6 : p%6=5) (n : ℤ) :
    ∃ z : ZMod p, z^3=n := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases h : (n:ZMod p)=0
  · exact ⟨0,by simp [h]⟩
  refine ⟨(n:ZMod p)^((2*p-1)/3),?_⟩
  rw [← pow_mul,show (2*p-1)/3*3=(p-1)*2+1 by omega,pow_succ,pow_mul,
    ZMod.pow_card_sub_one_eq_one h,one_pow,one_mul]

private theorem prime_coprime (hp : p.Prime) (h5 : 5≤p) (hs : s.natAbs=p)
    (hn : ¬(p:ℤ) ∣ n) : IsCoprime (s^3-4*n) s := by
  have hpr := Nat.prime_iff_prime_int.mp hp
  have hd : (p:ℤ) ∣ s := Int.natAbs_dvd_natAbs.mp (by simp [hs])
  have h4 : ¬(p:ℤ) ∣ 4 := by
    intro h
    have h' := Int.natAbs_dvd_natAbs.mpr h
    norm_num at h'
    exact Nat.not_dvd_of_pos_of_lt (by decide) h5 h'
  have hc : IsCoprime (s^3-4*n) (p:ℤ) := by
    apply IsCoprime.symm
    apply hpr.coprime_iff_not_dvd.mpr
    intro h
    have dv := dvd_sub (dvd_pow hd (by decide : (3:ℕ)≠0)) h
    rw [sub_sub_cancel] at dv
    exact (hpr.dvd_mul.mp dv).elim h4 hn
  have ha : |s|=(p:ℤ) := by rw [← Int.natCast_natAbs,hs]
  rcases le_total 0 s with h|h
  · rw [abs_of_nonneg h] at ha
    rwa [← ha] at hc
  · rw [abs_of_nonpos h] at ha
    rw [← ha] at hc
    simpa using hc.neg_right

theorem local_inert (n : ℤ) (h₄ : n%9≠4) (h₅ : n%9≠5)
    (hp : p.Prime) (h6 : p%6=5) (hn : ¬(p:ℤ) ∣ n) :
    ∀ v : ℤ, IntegralAtAll n (-(p:ℤ)*pairSum n) v ↔
      IsCoprime ((-(p:ℤ)*pairSum n)^3-4*n) v := by
  let s := -(p:ℤ)*pairSum n
  have hs : s.natAbs=p := by rcases unit_sum n with e|e <;> simp [s,e]
  have eq : ∃ j : ℤ, s^3=(pairSum n)^3+18*j := by
    obtain ⟨t,ht⟩ : ∃ t : ℤ, (p:ℤ)=6*t-1 := ⟨((p:ℤ)+1)/6,by omega⟩
    refine ⟨-(pairSum n)^3*t*(12*t^2-6*t+1),?_⟩
    unfold s
    rw [ht]
    ring
  obtain ⟨j,hj⟩ := eq
  have co : IsCoprime (s^3-4*n) (6*s) := by
    apply IsCoprime.mul_right _ (prime_coprime hp (by omega) hs hn)
    obtain ⟨a,b,e⟩ := (sign_coprime n h₄ h₅).of_mul_right_left
    exact ⟨a,b-3*a*j,by rw [hj]; linear_combination e⟩
  have hh : Nine n s := by
    have h : IntegralAtAll n (pairSum n) 1 := fun q _ =>
      local_all n h₄ h₅ 1 isCoprime_one_right q
    have h9 : (s:ZMod 9)^3=(pairSum n:ZMod 9)^3 := by
      rw [← Int.cast_pow,hj]
      push_cast
      simp [show (18:ZMod 9)=0 by decide]
    unfold Nine
    rw [h9]
    exact needed_nine h
  intro v
  refine ⟨fun h => (needed_coprime h).of_mul_right_right,fun h => ?_⟩
  apply sufficient
  refine ⟨co.mul_right h,hh,?_⟩
  intro q hq _ hd
  have dv := Int.natAbs_dvd_natAbs.mpr hd
  rw [hs] at dv
  have e : q=p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (by simpa using dv)
  subst q
  exact root_inert hp h6 n

theorem unbounded_prime (n : ℤ) (hn : n≠0) (h₄ : n%9≠4) (h₅ : n%9≠5) (M : ℕ) :
    ∃ s : ℤ, s.natAbs.Prime ∧ M<s.natAbs ∧
      ∀ v : ℤ, IntegralAtAll n s v ↔ IsCoprime (s^3-4*n) v := by
  obtain ⟨p,hp,pp,mod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (max M n.natAbs) (q:=6) (a:=5) (by decide) (by decide)
  have h : ¬(p:ℤ) ∣ n := by
    intro hd
    have dv := Int.natAbs_dvd_natAbs.mpr hd
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (show p∣n.natAbs by simpa using dv)
    omega
  have hs : (-(p:ℤ)*pairSum n).natAbs=p := by
    rcases unit_sum n with e|e <;> simp [e]
  exact ⟨-(p:ℤ)*pairSum n,by rwa [hs],by omega,local_inert n h₄ h₅ pp mod h⟩

#print axioms local_inert
#print axioms unbounded_prime

end ThreeCubesResearch.CuspIndex
