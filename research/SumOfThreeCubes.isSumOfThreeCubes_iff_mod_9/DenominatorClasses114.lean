import PrimeCoordinates114
import PrimitiveCubicValues

/-! Every unit progression contains arbitrarily large positive common
denominators of rational three-cube representations of 114. Each fraction
is in lowest terms. This statement uses no prime-values hypothesis. -/
namespace ThreeCubesResearch.DenominatorClasses114

open CubicPath CubicValueCRT PrimitiveCubicValues PrimeFamilies114

theorem in_every_progression {M : ℕ} (hm : M≠0) {r : ℤ} (hr : IsCoprime (M:ℤ) r) (L : ℕ) :
    ∃ D x y z : ℤ, (L:ℤ)<D ∧ D ≡ r [ZMOD (M:ℤ)] ∧ x^3+y^3+z^3=114*D^3 ∧
      IsCoprime D x ∧ IsCoprime D y ∧ IsCoprime D z := by
  classical
  choose R nz bound using PrimeCoordinates114.controlled
  let B := ∏ i, (R i).natAbs
  have bpos : 0<B := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2
    (fun i _ => Int.natAbs_ne_zero.2 (nz i)))
  let N := M*(2*B)
  have hn : 1<N := by
    have hpos : 0<M*B := Nat.mul_pos (Nat.pos_of_ne_zero hm) bpos
    rw [show N=2*(M*B) by dsimp [N]; ring]; omega
  have hMN : M∣N := dvd_mul_right _ _
  have hRi (i : Fin 9) : (R i).natAbs∣N :=
    (Finset.dvd_prod_of_mem (fun j => (R j).natAbs) (Finset.mem_univ i)).trans
      ((dvd_mul_left B 2).trans (dvd_mul_left _ M))
  obtain ⟨t,ht,hrt⟩ := unit_lift (by omega : N≠0) hMN hr
  obtain ⟨i,hi⟩ := AllPrimeClasses114.all_units N (by omega) t ht
  have ha : 0<family i 0 := by fin_cases i <;> decide +kernel
  obtain ⟨u,v,huv,hbig,hres⟩ := large_primitive ha hn ht hi L
  obtain ⟨W,hW,hon,hbound⟩ := bound i u v huv
  have hcop := transfer_coprime ht hres
  have cop (j : Fin 3) : IsCoprime (W 3) (W j.castSucc) := by
    rw [Int.isCoprime_iff_nat_coprime]
    apply Nat.coprime_of_dvd
    intro q hq hd hj
    have hd' : (q:ℤ)∣W 3 := Int.natAbs_dvd_natAbs.1 (by simpa using hd)
    have hj' : (q:ℤ)∣W j.castSucc := Int.natAbs_dvd_natAbs.1 (by simpa using hj)
    have hR := Int.natAbs_dvd_natAbs.2 (hbound j q hd' hj')
    have hNq : q∣N := (show q∣(R i).natAbs by simpa using hR).trans (hRi i)
    exact (Int.prime_iff_natAbs_prime.2 (by simpa using hq) : Prime (q:ℤ)).not_isUnit
      (hcop.isUnit_of_dvd' (by exact_mod_cast hNq) (hW ▸ hd'))
  have hwmod : W 3 ≡ t [ZMOD (N:ℤ)] := hW ▸ (Int.modEq_iff_dvd.2 hres)
  exact ⟨W 3,W 0,W 1,W 2,hW ▸ hbig,(hwmod.of_dvd (by exact_mod_cast hMN)).trans hrt,
    hon,cop 0,cop 1,cop 2⟩

end ThreeCubesResearch.DenominatorClasses114
