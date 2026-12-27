import Dec26LiftNorm
import InertPrimeCancellation
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Split prime divisors and lifting a square root of −3 at their powers. -/

namespace ThreeCubesResearch.CRSplit

def Split (d : ℤ) : Prop := ∀ p : ℕ, p.Prime → (p:ℤ) ∣ d → p % 3 = 1

variable {m a b : ℤ} {p : ℕ}

theorem Split.mul (ha : Split a) (hb : Split b) : Split (a * b) := by
  intro p hp h
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).elim (ha p hp) (hb p hp)

theorem coprime_of_prime (hf : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ a → ¬ (p:ℤ) ∣ b) :
    IsCoprime a b := by
  rw [Int.isCoprime_iff_nat_coprime]
  by_contra h
  obtain ⟨p,hp,hpa,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact hf p hp (Int.natAbs_dvd_natAbs.mp (by simpa using hpa))
    (Int.natAbs_dvd_natAbs.mp (by simpa using hpb))

theorem Split.six (ha : Split a) : IsCoprime a 6 := by
  apply coprime_of_prime
  intro p hp h d
  have hp6 : p ∣ 6 := by exact_mod_cast d
  rcases (hp.dvd_mul.mp (show p ∣ 2*3 from hp6)) with h2|h3
  · have : p=2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    have := ha p hp h
    omega
  · have : p=3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
    have := ha p hp h
    omega

theorem Split.two (ha : Split a) : IsCoprime a 2 :=
  ha.six.of_isCoprime_of_dvd_right (by decide)

theorem Split.three (ha : Split a) : IsCoprime a 3 :=
  ha.six.of_isCoprime_of_dvd_right (by decide)

theorem cast_ne {m : ℤ} (h : ¬(p:ℤ) ∣ m) : (m:ZMod p)≠0 :=
  fun e => h ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp e)

theorem prime_two_three (_hp : p.Prime) (gt : 3<p) :
    (2:ZMod p)≠0 ∧ (3:ZMod p)≠0 := by
  have h (i : ℕ) (hi : 0 < i) (hi' : i≤3) : (i:ZMod p)≠0 := by
    intro e
    have := Nat.le_of_dvd hi ((ZMod.natCast_eq_zero_iff i p).mp e)
    omega
  exact ⟨by exact_mod_cast h 2 (by decide) (by decide),
    by exact_mod_cast h 3 (by decide) (by decide)⟩

theorem inert_norm (hp : p.Prime) (gt : 3<p) (hi : p%3=2)
    {x y : ZMod p} (he : x^2+3*y^2=0) : x=0 ∧ y=0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h2,h3⟩ := prime_two_three hp gt
  have h : (x-y)^3=(2*y)^3 := by linear_combination (x-3*y)*he
  have hx : x-y=2*y := (InertPrimeCancellation.cube_bijective hi).injective h
  have hz : (2:ZMod p)^2*3*y^2=0 :=
    by linear_combination he-(x+3*y)*hx
  have hy := (pow_eq_zero_iff (by decide : 2≠0)).mp
    ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero (pow_ne_zero _ h2) h3))
  exact ⟨by linear_combination hx+3*hy,hy⟩

theorem split_sqrt_prime (hp : p.Prime) (hs : p%3=1) :
    ∃ j : ℤ, j^2 ≡ -3 [ZMOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,ho⟩ := exists_prime_orderOf_dvd_card (G:=(ZMod p)ˣ) 3
    (by rw [Fintype.card_units,ZMod.card];omega)
  have h3 : u^3=1 := by rw [←ho];exact pow_orderOf_eq_one _
  have ne : (u:ZMod p)≠1 := by intro h;have h1 : u=1 := Units.ext h;simp [h1] at ho
  have he : (u:ZMod p)^3=1 := congrArg (fun q : (ZMod p)ˣ => (q:ZMod p)) h3
  have h := (mul_eq_zero.mp (show ((u:ZMod p)-1)*((u:ZMod p)^2+u+1)=0 by
    linear_combination he)).resolve_left (sub_ne_zero.mpr ne)
  refine ⟨(2*(u:ZMod p)+1).val, (ZMod.intCast_eq_intCast_iff _ _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  linear_combination 4*h

theorem sqrt_double (hc : IsCoprime m 6) (hs : ∃ j : ℤ, j^2 ≡ -3 [ZMOD m]) :
    ∃ j : ℤ, j^2 ≡ -3 [ZMOD m^2] := by
  obtain ⟨u,v,e⟩ := hc
  obtain ⟨j,hj⟩ := hs
  obtain ⟨k,hk⟩ := hj.symm.dvd
  have h : j^2+3=m*k := by linear_combination hk
  refine ⟨j+j*v*(j^2+3),Int.ModEq.symm (Int.modEq_iff_dvd.mpr
    ⟨k*(u+(2*v+j^2*v^2)*k),?_⟩)⟩
  linear_combination (m*u+(2*v+j^2*v^2)*(j^2+3+m*k))*h-(j^2+3)*e

theorem split_sqrt_nat (n : ℕ) (hn : n≠0) (hs : Split n) :
    ∃ j : ℤ, j^2 ≡ -3 [ZMOD n] := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨0, by simp [Int.modEq_iff_dvd]⟩
  | coprime x y hx hy cp ihx ihy =>
    rw [Nat.cast_mul] at hs ⊢
    obtain ⟨a,ha⟩ := ihx (by omega) (fun p hp d => hs p hp (dvd_mul_of_dvd_left d _))
    obtain ⟨b,hb⟩ := ihy (by omega) (fun p hp d => hs p hp (dvd_mul_of_dvd_right d _))
    obtain ⟨j,hx,hy⟩ := NormLift.crt cp.isCoprime a b
    exact ⟨j,NormLift.combine cp.isCoprime ((hx.pow 2).symm.trans ha)
      ((hy.pow 2).symm.trans hb)⟩
  | prime_pow p k hp hk =>
    rw [Nat.cast_pow] at hs ⊢
    have hc := hs.six.of_isCoprime_of_dvd_left (dvd_pow_self _ hk.ne')
    have hsp := hs p hp (dvd_pow_self _ hk.ne')
    clear hn hs
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : k=0
      · subst k
        rw [pow_one]
        exact split_sqrt_prime hp hsp
      obtain ⟨j,hj⟩ := sqrt_double hc.pow_left (ih (by omega))
      refine ⟨j,hj.of_dvd ?_⟩
      rw [←pow_mul]
      exact pow_dvd_pow _ (by omega)

theorem Split.sqrt (hs : Split m) : ∃ j : ℤ, j^2 ≡ -3 [ZMOD m] := by
  have h : m≠0 := by
    rintro rfl
    have := hs 2 Nat.prime_two (dvd_zero _)
    omega
  obtain ⟨j,hj⟩ := split_sqrt_nat m.natAbs (by omega) (by
    intro p hp d
    exact hs p hp (dvd_trans d (by simp)))
  exact ⟨j,hj.of_dvd (by simp)⟩

#print axioms Split.sqrt
#print axioms inert_norm

end ThreeCubesResearch.CRSplit
