import DyadicLift
import PolygonalFinite

/-! # The large range of the practical number plus two hexagonal numbers theorem -/

namespace A373688

open PolygonalLift

def hexagonal (n : ℕ) := n*(2*n-1)

private theorem hex_cast (k : ℕ) : (hexagonal k : ℤ) = F 2 1 k := by
  rcases k with _ | k
  · simp [hexagonal,F]
  · unfold hexagonal F; push_cast [Nat.cast_sub (by omega : 1 ≤ 2*(k+1))]; ring

/-- Two short nonnegative indices represent every dyadic residue once `a ≥ 10`. -/
theorem short_residues (a : ℕ) (ha : 10 ≤ a) (n : ℕ) : ∃ k l : ℕ,
    3*k < 2^a ∧ 3*l < 2^a ∧ hexagonal k + hexagonal l ≡ n [MOD 2^a] := by
  obtain ⟨e,g,h,H,hh,hH,hdiv,hprod,hg⟩ := dyadic_scales a (by omega)
  have hmin : 32 ≤ H := by
    rw [hH]; exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℤ)) (by omega : 5 ≤ g)
  have helper (c d C E : ℤ) (hc : 3 < c) (hsmall : 3*c ≤ H) (hC : Odd C)
      (hder : 2*2*d=1*(c-1)) (identity : ∀ v, F 2 1 (c*v-d)+F 2 1 v=2*C*F 2 1 v+E)
      (hpar : Even ((n:ℤ)-E)) : ∃ k l : ℤ, 0 ≤ k ∧ 0 ≤ l ∧ 3*k < 2^a ∧ 3*l < 2^a ∧
          F 2 1 k + F 2 1 l ≡ n [ZMOD 2^a] := by
    rw [← hprod]
    exact two_slopes 2 1 c d C E h H 3 n e g (by decide) (by decide) hC hh hH hdiv (by decide)
      hder identity hpar (positive_digits c H 3 (by decide) hc hsmall)
  have all : ∃ k l : ℤ, 0 ≤ k ∧ 0 ≤ l ∧ 3*k < 2^a ∧ 3*l < 2^a ∧
      F 2 1 k + F 2 1 l ≡ n [ZMOD 2^a] := by
    rcases Int.even_or_odd' (n:ℤ) with ⟨b,hb|hb⟩
    · exact helper 9 2 41 10 (by decide) (by omega) (by decide) (by decide)
        (fun _ => by unfold F; ring) ⟨b-5,by omega⟩
    · exact helper 5 1 13 3 (by decide) (by omega) (by decide) (by decide)
        (fun _ => by unfold F; ring) ⟨b-1,by omega⟩
  obtain ⟨k,l,hk,hl,hkl,hll,hr⟩ := all
  lift k to ℕ using hk; lift l to ℕ using hl
  refine ⟨k,l, by exact_mod_cast hkl, by exact_mod_cast hll, Int.natCast_modEq_iff.mp ?_⟩
  push_cast; simpa only [hex_cast] using hr

/-- Every argument beyond the finite cutoff has the claimed representation. -/
theorem large_representation (n : ℕ) (hn : 524288 < n) :
    ∃ p k l : ℕ, 0 < p ∧ Nat.IsPractical p ∧ n = p+hexagonal k+hexagonal l := by
  obtain ⟨a,ha,hlo,hhi⟩ := dyadic_window 10 n (by norm_num; omega)
  obtain ⟨k,l,hk,hl,hcon⟩ := short_residues a ha n
  let M : ℕ := 2^a
  change M^2 < 2*n at hlo
  change n ≤ 2*M^2 at hhi
  change 3*k < M at hk
  change 3*l < M at hl
  have hksq := Nat.mul_self_lt_mul_self hk
  have hlsq := Nat.mul_self_lt_mul_self hl
  have upper (x : ℕ) : hexagonal x ≤ 2*x^2 := by
    unfold hexagonal
    calc x*(2*x-1) ≤ x*(2*x) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
         _ = _ := by ring
  have hlt : hexagonal k+hexagonal l<n := by nlinarith only [hksq,hlsq,upper k,upper l,hlo]
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hlt.le).mp hcon
  change n - (hexagonal k+hexagonal l) = M*t at ht
  have heq : n = M*t + hexagonal k + hexagonal l := by omega
  have ht0 : 0<t := by
    by_contra! h
    rw [show t=0 by omega, mul_zero] at ht
    omega
  have hp : 0 < M := by dsimp [M]; positivity
  have hbound : t ≤ 2*M := by
    apply Nat.le_of_mul_le_mul_left _ hp
    nlinarith only [heq,hhi,Nat.zero_le (hexagonal k),Nat.zero_le (hexagonal l)]
  exact ⟨M*t,k,l,Nat.mul_pos hp ht0,A373687.practical_dyadic ht0 hbound,heq⟩

/-- The hexagonal case of Somu and Tran's Conjecture 14, including the finite range. -/
theorem all_positive (n : ℕ) (hn : 0 < n) :
    ∃ p k l : ℕ, 0 < p ∧ Nat.IsPractical p ∧ n = p+hexagonal k+hexagonal l := by
  by_cases h : n ≤ 524288
  · exact PolygonalFinite.range_by_mask hexagonal 513 524288 (by decide +kernel) n hn h
  · exact large_representation n (by omega)

end A373688
