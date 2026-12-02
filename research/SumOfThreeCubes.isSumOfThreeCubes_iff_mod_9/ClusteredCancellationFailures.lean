import SquarefreeDenominatorClusters
import HarmonicCubeCancellation

/-! At a counterexample, each denominator in a squarefree cluster supports a
different genuine obstruction prime, all exceeding a prescribed threshold. -/
namespace ThreeCubesResearch.ClusteredCancellationFailures
open CubicPath CubicDenominatorGaps SumOfThreeCubes HarmonicCubeCancellation

theorem cluster {n : ℤ} (adm : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    (unrep : ¬IsSumOfThreeCubes n) (h : ℕ) :
    ∃ C : ℤ, 0<C ∧ ∀ L M : ℕ, 0<M → ∀ H : ℤ,
    ∃ (D : Fin h → ℤ) (p : Fin h → ℕ), Function.Injective D ∧ Function.Injective p ∧
      (∀ i, max H 1 < D i ∧ IsCoprime (M:ℤ) (D i) ∧ Squarefree (D i).natAbs ∧
        ReducedAt n (D i) (fun _ => True) ∧ L<p i ∧ p i∣(D i).natAbs ∧ FailsAt n (p i)) ∧
      (Pairwise fun i j => IsCoprime (D i) (D j)) ∧ ∀ i j, |D i-D j|^3≤C*(D i)^2 := by
  classical
  obtain ⟨C,cp,existsD⟩ := SquarefreeDenominatorClusters.all_coordinates adm unrep h
  refine ⟨C,cp,?_⟩
  intro L M mp H
  let K := max L (max 3 n.natAbs)
  let Q := M*K.factorial
  have qp : 0<Q := Nat.mul_pos mp (Nat.factorial_pos _)
  obtain ⟨D,inj,rep,dis,sq,width⟩ := existsD Q qp H
  have rough (i : Fin h) (l : ℕ) (lp : l.Prime) (dv : l∣(D i).natAbs) : K<l := by
    by_contra! le
    have md : l∣Q := (lp.dvd_factorial.mpr le).trans (dvd_mul_left ..)
    exact (Nat.prime_iff_prime_int.mp lp).not_isUnit ((rep i).2.1.isUnit_of_dvd'
      (by exact_mod_cast md) (Int.natCast_dvd.mpr dv))
  have fail (i : Fin h) : ∃ p : ℕ, p∣(D i).natAbs ∧ FailsAt n p := by
    have positive := (rep i).2.2.1
    have absD : ((D i).natAbs:ℤ)=D i := (Int.natCast_natAbs _).trans (abs_of_pos positive)
    obtain ⟨P,on,den,_⟩ := (rep i).2.2.2
    apply hit unrep (Int.natAbs_pos.mpr positive.ne') (sq i)
      (fun l lp dv => (le_max_right ..).trans_lt (rough i l lp dv))
    refine ⟨P 0,P 1,P 2,?_⟩
    change P 0^3+P 1^3+P 2^3=n*P 3^3 at on
    rw [absD,←den]
    linear_combination -on
  choose p dv failed using fail
  refine ⟨D,p,inj,?_,?_,dis,width⟩
  · intro i j e
    by_contra ne
    exact (Nat.prime_iff_prime_int.mp (failed i).1).not_isUnit ((dis ne).isUnit_of_dvd'
      (Int.natCast_dvd.mpr (dv i)) (Int.natCast_dvd.mpr (e ▸ dv j)))
  · intro i
    have lm : (M:ℤ)∣(Q:ℤ) := by exact_mod_cast (dvd_mul_right M K.factorial)
    exact ⟨(rep i).1,(rep i).2.1.of_isCoprime_of_dvd_left lm,sq i,(rep i).2.2,
      (le_max_left ..).trans_lt (rough i _ (failed i).1 (dv i)),dv i,failed i⟩

#print axioms cluster
end ThreeCubesResearch.ClusteredCancellationFailures
