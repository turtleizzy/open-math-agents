import DyadicLift
import PolygonalFinite

/-! # The large range of the practical number plus two decagonal numbers theorem -/

namespace A375582

open PolygonalLift

def decagonal (n : ℕ) := n*(4*n-3)

private theorem hex_cast (k : ℕ) : (decagonal k : ℤ) = F 4 3 k := by
  rcases k with _ | k
  · simp [decagonal,F]
  · unfold decagonal F; push_cast [Nat.cast_sub (by omega : 3 ≤ 4*(k+1))]; ring

/-- Two short nonnegative indices represent every dyadic residue once `a ≥ 14`. -/
private theorem generic_short_residues (a : ℕ) (ha : 14 ≤ a) (n : ℕ) : ∃ k l : ℕ,
    4*k < 2^a ∧ 4*l < 2^a ∧ decagonal k + decagonal l ≡ n [MOD 2^a] := by
  obtain ⟨e,g,h,H,hh,hH,hdiv,hprod,hg⟩ := dyadic_scales a (by omega)
  have hmin : 128 ≤ H := by
    rw [hH]; exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℤ)) (by omega : 7 ≤ g)
  have helper (c d C E : ℤ) (hc : 4 < c) (hsmall : 4*c ≤ H) (hC : Odd C)
      (hder : 2*4*d=3*(c-1)) (identity : ∀ v, F 4 3 (c*v-d)+F 4 3 v=2*C*F 4 3 v+E)
      (hpar : Even ((n:ℤ)-E)) : ∃ k l : ℤ, 0 ≤ k ∧ 0 ≤ l ∧ 4*k < 2^a ∧ 4*l < 2^a ∧
          F 4 3 k + F 4 3 l ≡ n [ZMOD 2^a] := by
    rw [← hprod]
    exact two_slopes 4 3 c d C E h H 4 n e g (by decide) (by decide) hC hh hH hdiv (by decide)
      hder identity hpar (positive_digits c H 4 (by decide) hc hsmall)
  have all : ∃ k l : ℤ, 0 ≤ k ∧ 0 ≤ l ∧ 4*k < 2^a ∧ 4*l < 2^a ∧
      F 4 3 k + F 4 3 l ≡ n [ZMOD 2^a] := by
    rcases Int.even_or_odd' (n:ℤ) with ⟨b,hb|hb⟩
    · exact helper 17 6 145 162 (by decide) (by omega) (by decide) (by decide)
        (fun _ => by unfold F; ring) ⟨b-81,by omega⟩
    · exact helper 9 3 41 45 (by decide) (by omega) (by decide) (by decide)
        (fun _ => by unfold F; ring) ⟨b-22,by omega⟩
  obtain ⟨k,l,hk,hl,hkl,hll,hr⟩ := all
  lift k to ℕ using hk; lift l to ℕ using hl
  refine ⟨k,l, by exact_mod_cast hkl, by exact_mod_cast hll, Int.natCast_modEq_iff.mp ?_⟩
  push_cast; simpa only [hex_cast] using hr

/-- Exact residue certificates cover the six smaller dyadic moduli. -/
theorem short_residues (a : ℕ) (ha : 8 ≤ a) (n : ℕ) : ∃ k l : ℕ,
    4*k < 2^a ∧ 4*l < 2^a ∧ decagonal k + decagonal l ≡ n [MOD 2^a] := by
  by_cases h : 14 ≤ a
  · exact generic_short_residues a h n
  have h' : a ≤ 13 := by omega
  have cert (e : ℕ) (hh : PolygonalFinite.residueMask decagonal (2^e/4) (2^e) = 2^(2^e)-1)
      (hsize : 4*(2^e/4-1)<2^e) :=
    PolygonalFinite.short_by_mask decagonal (2^e/4) (2^e) 4 (by positivity) hsize hh n
  interval_cases a <;> exact cert _ (by decide +kernel) (by decide)

/-- Every argument beyond the finite cutoff has the claimed representation. -/
theorem large_representation (n : ℕ) (hn : 32768 < n) :
    ∃ p k l : ℕ, 0 < p ∧ Nat.IsPractical p ∧ n = p+decagonal k+decagonal l := by
  obtain ⟨a,ha,hlo,hhi⟩ := dyadic_window 8 n (by norm_num; omega)
  obtain ⟨k,l,hk,hl,hcon⟩ := short_residues a ha n
  let M : ℕ := 2^a
  change M^2 < 2*n at hlo
  change n ≤ 2*M^2 at hhi
  change 4*k < M at hk
  change 4*l < M at hl
  have hksq := Nat.mul_self_lt_mul_self hk
  have hlsq := Nat.mul_self_lt_mul_self hl
  have upper (x : ℕ) : decagonal x ≤ 4*x^2 := by
    unfold decagonal
    calc x*(4*x-3) ≤ x*(4*x) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
         _ = _ := by ring
  have hlt : decagonal k+decagonal l<n := by nlinarith only [hksq,hlsq,upper k,upper l,hlo]
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hcon
  change n - (decagonal k+decagonal l) = M*t at ht
  have heq : n = M*t + decagonal k + decagonal l := by omega
  have ht0 : 0<t := by
    by_contra! h
    rw [show t=0 by omega, mul_zero] at ht
    omega
  have hp : 0 < M := by dsimp [M]; positivity
  have hbound : t ≤ 2*M := by
    apply Nat.le_of_mul_le_mul_left _ hp
    nlinarith only [heq,hhi,Nat.zero_le (decagonal k),Nat.zero_le (decagonal l)]
  exact ⟨M*t,k,l,Nat.mul_pos hp ht0,A373687.practical_dyadic ht0 hbound,heq⟩

/-- The decagonal case of Somu and Tran's Conjecture 14, including the finite range. -/
theorem all_positive (n : ℕ) (hn : 0 < n) :
    ∃ p k l : ℕ, 0 < p ∧ Nat.IsPractical p ∧ n = p+decagonal k+decagonal l := by
  by_cases h : n ≤ 32768
  · exact PolygonalFinite.range_by_mask decagonal 92 32768 (by decide +kernel) n hn h
  · exact large_representation n (by omega)

end A375582
