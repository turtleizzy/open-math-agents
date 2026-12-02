import DenominatorAvoidance
import ExceptionalCore

/-! Denominators for rational sums of three cubes can avoid a prescribed
initial segment of primes. Apart from a single factor 3, all remaining
prime divisors may be taken congruent to 1 modulo 3. -/

namespace ThreeCubesResearch
namespace SplitDenominators

open SumOfThreeCubes DenominatorAvoidance

private def normParameter (j : ℤ) := 1-3*j+9*j^2

private def test (k s : ℤ) := s*normFactor k s

private theorem small_difference (k s : ℤ) :
    s*(s^9-1)=(s^3+k)*test k s-s*(1+k)*test k 1 := by
  unfold test normFactor
  ring

private theorem three_choices (n : ℤ) (p : ℕ) (hp : p.Prime)
    (h1 : (p : ℤ) ∣ test (3*n) 1) (h7 : (p : ℤ) ∣ test (3*n) 7) :
    ¬(p : ℤ) ∣ test (3*n) 13 := by
  intro h13
  have diff (s : ℤ) (h : (p : ℤ) ∣ test (3*n) s) : (p : ℤ) ∣ s*(s^9-1) := by
    rw [small_difference (3*n) s]
    exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right h1 _)
  have hA := diff 7 h7
  have hB := diff 13 h13
  norm_num at hA hB
  have h54 : (p : ℤ) ∣ 54 := by
    rw [show (54 : ℤ) = -288174879*282475242+590477*137858491836 by norm_num]
    exact dvd_add (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_right hB _)
  have hn : p ∣ 2*3^3 := by exact_mod_cast h54
  rcases hp.dvd_mul.mp hn with ht | ht
  · have ep := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 ht
    subst p
    have t : ∀ x : ZMod 2, 1-3*x+(3*x)^2 ≠ 0 := by decide
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 h1
    simp [test,normFactor] at e
  · have ep := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow ht)
    subst p
    unfold test normFactor at h1
    have he : (3 : ℤ) ∣ 1 := by
      obtain ⟨v,hv⟩ := h1
      exact ⟨v+n-3*n^2,by linear_combination hv⟩
    norm_num at he

/-- For each prime p up to B the reductions of j select one of 0,1,-1.
The corresponding values of the norm parameter are 1,7,13. -/
private def index (k : ℤ) (B : ℕ) : ℤ :=
  (1-(test k 1)^B.factorial)*(2*(test k 7)^B.factorial-1)

private theorem small_prime {n : ℤ} {B p : ℕ} (hp : p.Prime) (hle : p ≤ B) :
    let s := normParameter (index (3*n) B)
    ¬(p : ℤ) ∣ test (3*n) s := by
  let : Fact p.Prime := ⟨hp⟩
  let k := 3*n
  let j := index k B
  have hE := Nat.factorial_ne_zero B
  have hprod (a : ℤ) (ha : ¬(p : ℤ) ∣ a) : (a : ZMod p)^B.factorial=1 := by
    have hp2 := hp.two_le
    obtain ⟨t,ht⟩ := Nat.dvd_factorial (by omega : 0<p-1) (by omega : p-1≤B)
    rw [ht,pow_mul,ZMod.pow_card_sub_one_eq_one (by
      exact fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h)),one_pow]
  have hzero (a : ℤ) (ha : (p : ℤ) ∣ a) : (a : ZMod p)^B.factorial=0 := by
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 ha,zero_pow hE]
  have transfer (v : ℤ) (hv : (j : ZMod p)=v)
      (good : ¬(p : ℤ) ∣ test k (normParameter v)) : ¬(p : ℤ) ∣ test k (normParameter j) := by
    intro bad
    apply good
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
    have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 bad
    unfold test normParameter normFactor at *
    push_cast at eq ⊢
    rwa [hv] at eq
  change ¬(p : ℤ) ∣ test k (normParameter j)
  by_cases h1 : (p : ℤ) ∣ test k 1
  · by_cases h7 : (p : ℤ) ∣ test k 7
    · apply transfer (-1) _ (by simpa [normParameter] using three_choices n p hp h1 h7)
      dsimp [j,index]
      push_cast
      rw [hzero _ h1,hzero _ h7]
      ring
    · apply transfer 1 _ (by simpa [normParameter] using h7)
      dsimp [j,index]
      push_cast
      rw [hzero _ h1,hprod _ h7]
      ring
  · apply transfer 0 _ (by simpa [normParameter] using h1)
    dsimp [j,index]
    push_cast
    rw [hprod _ h1]
    ring

/-- The other denominator primes may all be taken arbitrarily large and split.
Here D is the cofactor of the explicit 3 in the denominator. -/
theorem arbitrarily_large (n : ℤ) (B : ℕ) :
    ∃ D : ℤ, 0 < D ∧ IsSumOfThreeCubes ((3*D)^3*n) ∧
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ D → B < p ∧ p % 3=1) := by
  by_cases hn : n=0
  · subst n
    refine ⟨1,by decide,⟨0,0,0,by norm_num⟩,?_⟩
    intro p hp hd
    have h : p ∣ 1 := by exact_mod_cast hd
    exact (hp.ne_one (Nat.dvd_one.mp h)).elim
  let L := B+n.natAbs+3
  let j := index (3*n) L
  let s := normParameter j
  let H := normFactor (3*n) s
  let D := s^2*H
  have hspos : 0 < s := by
    dsimp only [s,normParameter]
    nlinarith [sq_nonneg (6*j-1)]
  have hH : 0 < H := by
    have h6 : 0 < s^6 := pow_pos hspos _
    dsimp only [H,normFactor]
    nlinarith [sq_nonneg (s^3-2*(3*n))]
  have hsmall (p : ℕ) (hp : p.Prime) (hle : p ≤ L) :
      ¬(p : ℤ) ∣ s ∧ ¬(p : ℤ) ∣ H := by
    have h := small_prime (n:=n) hp hle
    exact ⟨fun he => h (dvd_mul_of_dvd_left he _),fun he => h (dvd_mul_of_dvd_right he _)⟩
  have hcop : IsCoprime s n := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def]
    apply Nat.coprime_of_dvd
    intro p hp hs hn'
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hn'
    exact (hsmall p hp (by dsimp [L]; omega)).1 (Int.natAbs_dvd_natAbs.mp (by simpa using hs))
  have h3s := (hsmall 3 Nat.prime_three (by dsimp [L]; omega)).1
  have h3s3 : ¬(3 : ℤ) ∣ s^3 := fun hd =>
    h3s ((show Prime (3 : ℤ) by norm_num).dvd_of_dvd_pow hd)
  refine ⟨D,mul_pos (sq_pos_of_ne_zero hspos.ne') hH,?_,?_⟩
  · convert richmond_identity (3*n) s using 1
    dsimp [D,H]
    ring
  · intro p hp hpd
    have pp : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
    rcases pp.dvd_or_dvd hpd with h | h
    · have hs := pp.dvd_of_dvd_pow h
      have hgt : L < p := by by_contra! hh; exact (hsmall _ hp hh).1 hs
      refine ⟨by dsimp [L] at hgt; omega,?_⟩
      apply prime_of_primitive_norm (a:=1) (b:=j) (isCoprime_one_left) (by decide) p hp
      simpa [s,normParameter] using hs
    · have hgt : L < p := by by_contra! hh; exact (hsmall _ hp hh).2 h
      refine ⟨by dsimp [L] at hgt; omega,?_⟩
      apply prime_of_primitive_norm (a:=s^3) (b:=n) hcop.pow_left h3s3 p hp
      change (p : ℤ) ∣ s^6-3*n*s^3+(3*n)^2 at h
      convert h using 1; ring

end SplitDenominators
end ThreeCubesResearch
