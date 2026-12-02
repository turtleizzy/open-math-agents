import CubicClusterSieve

/-! The residue choice persists on a full scalar progression. The
resultants remove common value primes, and the fixed second coordinates
control the primitivity of each parameter pair. -/
noncomputable section
namespace ThreeCubesResearch.CubicClusterProgressions

open Finset Polynomial SquarefreeCubicSector SquarefreeCubicSeparation
open PrimeDenominatorForms CubicClusterRows CubicClusterSieve

theorem choose {a b c d r s : ℤ} {h : ℕ} {t : Fin h → ℤ}
    (ha : a≠0) (nf : CubicGapOrbit.Nonvanishing a b c d)
    (inj : Function.Injective t) (side : ∀ i, s-3*a*t i≠0)
    (localUnit : ∀ p : ℕ, p.Prime → ∃ x : ℤ, ¬(p:ℤ)∣(∏ i, poly (row a b c d r s (t i))).eval x)
    {M : ℕ} (mp : 0<M) (N : ℤ) :
    ∃ k : ℤ, N<k ∧
      (∀ i, IsCoprime (k+(r+b*t i)) (s-3*a*t i)) ∧
      (∀ i, IsCoprime (M:ℤ) (evaluate (row a b c d r s (t i)) k 1)) ∧
      Pairwise fun i j => IsCoprime (evaluate (row a b c d r s (t i)) k 1)
        (evaluate (row a b c d r s (t j)) k 1) := by
  classical
  let F (i : Fin h) := row a b c d r s (t i)
  let Q := ∏ i, poly (F i)
  obtain ⟨R,rp,bound⟩ := common_bound F (fun i => (lead ..).trans_ne ha)
    (fun i _ ne => coprime_rows ha nf (side i) (inj.ne ne))
  let B := ∏ i, (s-3*a*t i).natAbs
  let L := M*R*B
  have bp : 0<B := Finset.prod_pos (fun i _ => Int.natAbs_pos.mpr (side i))
  have lp : 0<L := Nat.mul_pos (Nat.mul_pos mp rp) bp
  obtain ⟨v,vu⟩ := FlexAvoidance.select Q L lp.ne' localUnit
  let z := |N|+|v|+1
  let k := v+(L:ℤ)*z
  have Lpos : 1≤(L:ℤ) := by exact_mod_cast lp
  have kn : N<k := by
    have hz : 0≤z := by dsimp [z]; positivity
    have lo := mul_le_mul_of_nonneg_right Lpos hz
    dsimp [k,z] at *
    linarith [le_abs_self N,neg_le_abs v]
  have zm : (L:ℤ)∣v-k := ⟨-z,by dsimp [k];ring⟩
  have U : IsCoprime (L:ℤ) (Q.eval k) := CubicValueCRT.transfer_coprime vu
    (zm.trans (sub_dvd_eval_sub v k Q))
  have indiv (i : Fin h) : IsCoprime (L:ℤ) (evaluate (F i) k 1) := by
    apply U.of_isCoprime_of_dvd_right
    rw [show Q.eval k = ∏ j, (poly (F j)).eval k by simp [Q,eval_prod],←eval_poly]
    exact dvd_prod_of_mem _ (mem_univ i)
  have md : M∣L := (dvd_mul_right M R).trans (dvd_mul_right ..)
  have rd : R∣L := (dvd_mul_left R M).trans (dvd_mul_right ..)
  have sd (i : Fin h) : (s-3*a*t i).natAbs∣L :=
    (dvd_prod_of_mem (fun j => (s-3*a*t j).natAbs) (mem_univ i)).trans (dvd_mul_left ..)
  have ban (i : Fin h) (p : ℕ) (pp : p.Prime) (pl : p∣L) :
      ¬(p:ℤ)∣evaluate (F i) k 1 := fun bad =>
    (Int.prime_iff_natAbs_prime.mpr (by simpa using pp) : Prime (p:ℤ)).not_isUnit
      ((indiv i).isUnit_of_dvd' (by exact_mod_cast pl) bad)
  refine ⟨k,kn,?_,fun i => (indiv i).of_isCoprime_of_dvd_left (by exact_mod_cast md),?_⟩
  · intro i
    apply Int.isCoprime_iff_nat_coprime.mpr
    apply Nat.coprime_of_dvd
    intro p pp px py
    apply ban i p pp (py.trans (sd i))
    change (p:ℤ)∣evaluate (row a b c d r s (t i)) k 1
    rw [value,mul_one,mul_one]
    have x := Int.natCast_dvd.mpr px
    have y := Int.natCast_dvd.mpr py
    dsimp [form]
    exact dvd_add (dvd_add (dvd_add
      (dvd_mul_of_dvd_right (x.trans (dvd_pow_self _ (by decide : 3≠0))) _)
      (dvd_mul_of_dvd_right y _)) (dvd_mul_of_dvd_right (y.trans (dvd_pow_self _ (by decide : 2≠0))) _))
      (dvd_mul_of_dvd_right (y.trans (dvd_pow_self _ (by decide : 3≠0))) _)
  · intro i j ne
    apply Int.isCoprime_iff_nat_coprime.mpr
    apply Nat.coprime_of_dvd
    intro p pp hi hj
    have fi := Int.natCast_dvd.mpr hi
    have fj := Int.natCast_dvd.mpr hj
    exact ban i p pp ((bound i j ne k 1 isCoprime_one_right p fi fj).trans rd) fi

#print axioms choose
end ThreeCubesResearch.CubicClusterProgressions
