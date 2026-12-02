import HBMTranslatedRegularSupport

/-! One translated subprogression suffices to arrange that every squarefree
ideal divisor occurring in its primitive sequence has regular squarefree norm.
This applies to the prime-existence problem without summing exceptional
ideal components. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedSiftedProgression
open NumberField PrimeDenominatorForms HBMTranslatedRegularIdeals HBMTranslatedNormIdeal
open HBMTranslatedRegularSupport HBMTranslatedSieveIdeal HBMTranslatedGoodFactor
variable (a b c d : ℤ) [hir : Fact (Irreducible (polynomial a b c d))]
local notation "K" => AdjoinRoot (polynomial a b c d)
local notation "O" => 𝓞 K
local notation "U" => gen a b c d

private theorem int_unit {x : ℤ} {n : ℕ} (cp : x.natAbs.Coprime n) : IsUnit (x:ZMod n) := by
  apply (ZMod.coe_int_isUnit_iff_isCoprime ..).2
  rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def,Int.natAbs_natCast]
  exact cp.symm.gcd_eq_one

def bad (M : ℕ) : ℕ := M*a.natAbs*d.natAbs*RingOfIntegers.exponent U

/-- Once the new progression is selected, every squarefree ideal divisor of
any primitive point belongs to the regular family of the proven Type I
theorem, as soon as its norm is at most 2Q. -/
theorem sifted (ai : a≠0) (di : d≠0) (cp : IsCoprime a d) {M : ℕ} (mp : 0 < M)
    (r s : ℤ) (fixed : ∀ p : ℕ,p.Prime → ∃ i j : ℤ,¬(p:ℤ)∣form a b c d (r+M*i) (s+M*j)) :
    let B := bad a b c d M
    ∃ u v : ℤ,(∀ p : ℕ,p.Prime → ∃ i j : ℤ,
      ¬(p:ℤ)∣form a b c d ((r+M*u)+(M*B:ℕ)*i) ((s+M*v)+(M*B:ℕ)*j)) ∧
      ∀ x y : ℤ,(((r+M*u)+(M*B:ℕ)*x:ℤ).natAbs).Coprime (((s+M*v)+(M*B:ℕ)*y:ℤ).natAbs) →
      ∀ I : Ideal O,I∣sieveIdeal a b c d (M*B) (r+M*u) (s+M*v) x y → Squarefree I →
      ∀ Q : ℕ,I.absNorm≤2*Q → Regular a b c d I (M*B) Q := by
  let E := RingOfIntegers.exponent U
  let B := bad a b c d M
  have ep : 0<E := Nat.pos_of_ne_zero (good_exponent a b c d ai)
  have bp : 0<B := by dsimp [B,bad];exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos mp (Int.natAbs_pos.2 ai)) (Int.natAbs_pos.2 di)) ep
  have ba : a.natAbs∣B := by dsimp [B,bad];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _
  have bd : d.natAbs∣B := by dsimp [B,bad];exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have bM : M∣B := by dsimp [B,bad];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  have bE : E∣B := dvd_mul_left ..
  obtain ⟨u,v,fix,avoid⟩ := refined_coprime a b c d ai cp bp r s fixed
  refine ⟨u,v,fix,?_⟩
  intro x y xy I dv sq Q ub
  have co := avoid x y I dv
  have lead : a.natAbs.Coprime I.absNorm := Nat.Coprime.of_dvd_left ba co
  have cond : E.Coprime I.absNorm := Nat.Coprime.of_dvd_left bE co
  have mem : elt a b c d ((r+M*u)+(M*B:ℕ)*x) ((s+M*v)+(M*B:ℕ)*y)∈I := by
    rw [←Ideal.span_singleton_le_iff_mem,←Ideal.dvd_iff_le,product]
    exact dvd_mul_of_dvd_right dv _
  refine ⟨squarefree_norm a b c d _ _ xy I sq mem ?_,ub,int_unit lead,
    int_unit (Nat.Coprime.of_dvd_left bd co),(ZMod.isUnit_iff_coprime ..).2
    ((Nat.Coprime.of_dvd_left bM co).mul_left co),(ZMod.isUnit_iff_coprime ..).2 cond⟩
  intro p _ h
  exact ⟨int_unit (Nat.Coprime.of_dvd_right h lead),(ZMod.isUnit_iff_coprime ..).2 (Nat.Coprime.of_dvd_right h cond)⟩
#print axioms sifted
end ThreeCubesResearch.HBMTranslatedSiftedProgression
