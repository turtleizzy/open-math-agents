import HBMTranslatedAvoidBad
import HBMTranslatedRegularIdeals

/-! The actual normalized ideal in the HBM sieve sequence, its norm, its
regular divisors and avoidance of exceptional primes. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedSieveIdeal
open scoped Classical
open NumberField PrimeDenominatorForms HBMTranslatedNormIdeal
variable (a b c d : ℤ) [hir : Fact (Irreducible (polynomial a b c d))]
local notation "K" => AdjoinRoot (polynomial a b c d)
local notation "O" => 𝓞 K
local notation "U" => gen a b c d

def elt (x y : ℤ) : O := (a:O)*x+U*y

private theorem denominator_dvd (M : ℕ) (r s x y : ℤ) :
    common a b c d M r s∣Ideal.span {elt a b c d (r+M*x) (s+M*y)} := by
  let C := common a b c d M r s
  have c0 : (a:O)*r+U*s∈C := Ideal.subset_span (by simp)
  have cx : (M:O)*a∈C := Ideal.subset_span (by simp)
  have cy : (M:O)*U∈C := Ideal.subset_span (by simp)
  rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
  convert C.add_mem (C.add_mem c0 (C.mul_mem_left (x:O) cx)) (C.mul_mem_left (y:O) cy) using 1
  unfold elt
  push_cast
  ring

def sieveIdeal (M : ℕ) (r s x y : ℤ) : Ideal O :=
  (denominator_dvd a b c d M r s x y).choose

theorem product (M : ℕ) (r s x y : ℤ) :
    Ideal.span {elt a b c d (r+M*x) (s+M*y)}=common a b c d M r s*sieveIdeal a b c d M r s x y :=
  (denominator_dvd a b c d M r s x y).choose_spec

theorem norm (ai : a≠0) (cp : IsCoprime a d) (M : ℕ) (r s : ℤ)
    (fixed : ∀ p : ℕ,p.Prime → ∃ i j : ℤ,¬(p:ℤ)∣form a b c d (r+M*i) (s+M*j)) (x y : ℤ) :
    (sieveIdeal a b c d M r s x y).absNorm=(form a b c d (r+M*x) (s+M*y)).natAbs := by
  have eq := congrArg Ideal.absNorm (product a b c d M r s x y)
  rw [map_mul,Ideal.absNorm_span_singleton,translated_common_norm a b c d ai cp M r s fixed] at eq
  change (Algebra.norm ℤ ((a:O)*((r+M*x:ℤ):O)+U*((s+M*y:ℤ):O))).natAbs=_ at eq
  rw [norm_linear a b c d ai,Int.natAbs_mul,Int.natAbs_pow] at eq
  exact (Nat.mul_left_cancel (pow_pos (Int.natAbs_pos.2 ai) 2) eq).symm

theorem divisor_iff (ai : a≠0) (cp : IsCoprime a d) (M : ℕ) (r s : ℤ)
    (fixed : ∀ p : ℕ,p.Prime → ∃ i j : ℤ,¬(p:ℤ)∣form a b c d (r+M*i) (s+M*j))
    (I : Ideal O) (good : IsUnit (a:ZMod I.absNorm)) (x y : ℤ) :
    I∣sieveIdeal a b c d M r s x y ↔ elt a b c d (r+M*x) (s+M*y)∈I := by
  let C := common a b c d M r s
  have hcp : Nat.Coprime I.absNorm a.natAbs := by
    have z := Int.isCoprime_iff_gcd_eq_one.1 ((ZMod.coe_int_isUnit_iff_isCoprime ..).1 good)
    simpa [Int.gcd_def] using z
  have co : Nat.Coprime I.absNorm C.absNorm := by
    change Nat.Coprime I.absNorm (common a b c d M r s).absNorm
    rw [translated_common_norm a b c d ai cp M r s fixed]
    exact hcp.pow_right _
  have rel : IsRelPrime I C := by
    intro J ji jc
    have jI := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.1 ji)
    have jC := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.1 jc)
    exact Ideal.isUnit_iff.2 (Ideal.absNorm_eq_one_iff.1 (Nat.dvd_one.1 (co.gcd_eq_one ▸ Nat.dvd_gcd jI jC)))
  rw [←Ideal.span_singleton_le_iff_mem,←Ideal.dvd_iff_le,product]
  exact ⟨fun h => dvd_mul_of_dvd_right h _,rel.dvd_of_dvd_mul_left⟩

/-- The normalized ideals in a refined progression have no divisor lying
over the excluded primes. The refined form still has no fixed prime. -/
theorem refined_coprime (ai : a≠0) (cp : IsCoprime a d) {M B : ℕ} (bp : 0<B) (r s : ℤ)
    (fixed : ∀ p : ℕ,p.Prime → ∃ i j : ℤ,¬(p:ℤ)∣form a b c d (r+M*i) (s+M*j)) :
    ∃ u v : ℤ,(∀ p : ℕ,p.Prime → ∃ i j : ℤ,
      ¬(p:ℤ)∣form a b c d ((r+M*u)+(M*B:ℕ)*i) ((s+M*v)+(M*B:ℕ)*j)) ∧
      ∀ x y : ℤ,∀ I : Ideal O,I∣sieveIdeal a b c d (M*B) (r+M*u) (s+M*v) x y → B.Coprime I.absNorm := by
  obtain ⟨u,v,avoid,newFixed⟩ := HBMTranslatedAvoidBad.refine bp fixed
  refine ⟨u,v,newFixed,fun x y I idiv => ?_⟩
  have div := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.1 idiv)
  rw [norm a b c d ai cp _ _ _ newFixed] at div
  exact Nat.Coprime.of_dvd_right div (avoid x y)
#print axioms norm
#print axioms divisor_iff
#print axioms refined_coprime
end ThreeCubesResearch.HBMTranslatedSieveIdeal
