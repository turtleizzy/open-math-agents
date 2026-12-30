import Dec30PellGridCriterion
import Dec30CubeDetectPrime

/-! One prime handles all Lucas recurrences in a finite interval while testing the chosen noncube. -/
namespace ThreeCubesResearch.Monitor

open Finset PellGrid CubeDetect NX.Toric
open scoped Classical

set_option maxHeartbeats 1800000

variable {p B j : ℕ} {n m : ℤ} {P : Test}

def Strong (B p : ℕ) : Prop :=
  Nat.Prime p ∧ B< p ∧ (∀ L : ℕ, 0< L → L≤ B → (p:ZMod L)=1) ∧ 3 ∣ p-1 ∧
  ∀ U : ℤ, U≠0 → U.natAbs≤ B → ∀ j : ℕ, j ∣ p-1 → p ∣ (lucas U j).natAbs →
    (3000*B.factorial)^2*p < j^2

theorem extend (B : ℕ) (m : ℤ) :
    ∃ p : ℕ, Strong B p ∧ (Noncube m → ∀ y : ZMod p, y^3≠m) := by
  let T := (Icc (-(B:ℤ)) B).erase 0
  let F (j : ℕ) := ∏ U ∈ T, (lucas U j).natAbs
  let H := ∏ U ∈ T, (2*U.natAbs+1)
  have d : 1≤ H := Finset.one_le_prod' (fun i _ => Nat.le_add_left 1 _)
  have l (j : ℕ) (z : 0< j) : 0< F j ∧ F j≤ H^j := by
    refine ⟨prod_pos fun U h => (lucas_size (mem_erase.mp h).1 j z).1,?_⟩
    rw [show H^j=∏ U ∈ T, (2*U.natAbs+1)^j from (Finset.prod_pow T j (fun U => 2*U.natAbs+1)).symm]
    exact prod_le_prod' fun U h => (lucas_size (mem_erase.mp h).1 j z).2
  let L := 3*B.factorial
  have lp : 0< L := Nat.mul_pos (by decide) (Nat.factorial_pos B)
  have r : ∃ p : ℕ, Nat.Prime p ∧ B< p ∧ (p:ZMod L)=1 ∧
      (∀ j : ℕ, j ∣ p-1 → p ∣ F j → (3000*B.factorial)^2*p< j^2) ∧
      (Noncube m → ∀ y : ZMod p, y^3≠m) := by
    by_cases v : Noncube m
    · obtain ⟨p,h,b,e,q,t⟩ := CubeDetect.sequence_prime F d l lp
        (dvd_mul_right 3 _) v (3000*B.factorial) B
      exact ⟨p,h,b,e,q,fun _ => t⟩
    obtain ⟨p,h,b,e,q⟩ := Sieve.sequence_prime F d l lp (3000*B.factorial) B
    exact ⟨p,h,b,e,q,fun a => (v a).elim⟩
  obtain ⟨p,h,b,e,q,t⟩ := r
  have a : p≡1 [MOD L] := (ZMod.natCast_eq_natCast_iff p 1 L).mp (by simpa using e)
  refine ⟨p,⟨h,b,?_,(Nat.modEq_iff_dvd' h.one_le).mp
    (a.symm.of_dvd (dvd_mul_right 3 _)),?_⟩,t⟩
  · intro D u g
    have y := a.of_dvd ((Nat.dvd_factorial u g).trans (dvd_mul_left _ 3))
    simpa using (ZMod.natCast_eq_natCast_iff p 1 D).mpr y
  intro U z y j i v
  have w : U ∈ T := mem_erase.mpr ⟨z,mem_Icc.mpr (by omega)⟩
  exact q j i (v.trans (dvd_prod_of_mem (fun u => (lucas u j).natAbs) w))

#print axioms extend

end ThreeCubesResearch.Monitor
