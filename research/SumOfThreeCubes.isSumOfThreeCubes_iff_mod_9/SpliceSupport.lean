import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.NormNum

/-! Partitioning finite local data by the prime support of a fixed
integer, and bounding the possible bad primes of a polynomial path. -/
namespace ThreeCubesResearch.SpliceSupport
open Polynomial

theorem split (J T : ℕ) (hJ : J≠0) :
    ∃ a b : ℕ, J=a*b ∧ a.Coprime T ∧ ∀ p : ℕ, p.Prime → p∣b → p∣T := by
  induction J using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨1,1,rfl,Nat.coprime_one_left _,fun p hp d => (hp.not_dvd_one d).elim⟩
  | prime_pow p e hp he =>
    by_cases hd : p∣T
    · refine ⟨1,p^e,by simp,Nat.coprime_one_left _,?_⟩
      intro q hq h
      rwa [(Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h)]
    · exact ⟨p^e,1,by simp,(hp.coprime_iff_not_dvd.2 hd).pow_left _,fun p hp d => (hp.not_dvd_one d).elim⟩
  | coprime a b ha hb hab ihA ihB =>
    obtain ⟨x,y,a',hx,hy⟩ := ihA (by omega)
    obtain ⟨z,w,b',hz,hw⟩ := ihB (by omega)
    exact ⟨x*z,y*w,by rw [a',b']; ac_rfl,hx.mul_left hz,
      fun p hp h => (hp.dvd_mul.1 h).elim (hy p hp) (hw p hp)⟩

theorem common_bound (f h : ℤ[X]) (hf : f≠0)
    (hc : IsCoprime (f.map (Int.castRingHom ℚ)) (h.map (Int.castRingHom ℚ))) :
    ∃ R : ℤ, R≠0 ∧ ∀ p t : ℤ, p∣f.eval t → p∣h.eval t → p∣R := by
  by_cases hd : f.natDegree=0
  · obtain ⟨a,ha⟩ := natDegree_eq_zero.mp hd
    refine ⟨a,fun z => hf (by rw [←ha,z]; simp),fun p t hp _ => ?_⟩
    simpa [←ha] using hp
  let R := f.resultant h f.natDegree h.natDegree
  have hn := resultant_ne_zero _ _ hc
  rw [natDegree_map_eq_of_injective Int.cast_injective,
    natDegree_map_eq_of_injective Int.cast_injective,resultant_map_map] at hn
  have nR : R≠0 := fun z => hn (by change (Int.castRingHom ℚ) R=0; rw [z,map_zero])
  obtain ⟨a,b,_,_,eq⟩ := exists_mul_add_mul_eq_C_resultant f h le_rfl le_rfl (Or.inl hd)
  refine ⟨R,nR,fun p t hp hq => ?_⟩
  have ez := congrArg (eval t) eq
  simp only [eval_add,eval_mul,eval_C] at ez
  change p ∣ f.resultant h
  exact ez ▸ dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_left hq _)

#print axioms split
#print axioms common_bound
end ThreeCubesResearch.SpliceSupport
