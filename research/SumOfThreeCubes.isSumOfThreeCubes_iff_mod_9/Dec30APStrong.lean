import Dec30APPrime

/-! Primes for simultaneous residues and every Lucas recurrence in a finite interval. -/
namespace ThreeCubesResearch.AP

open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {A B D : ℕ → Prop} {s w u : ℝ}

open CubeDetect
variable {L p q : ℕ} {m : ℤ} {S : Finset ℕ}

variable {u' : ℤ} {T : List ℤ}

open Monitor PellGrid

theorem find (B : ℕ) (n : 0 ∉ T) (v : Outside T m) :
    ∃ p : ℕ, Strong B p ∧ Forced T p ∧ ∀ y : ZMod p, y^3≠m := by
  let J := (Icc (-(B:ℤ)) B).erase 0
  let F (j : ℕ) := ∏ U ∈ J, (lucas U j).natAbs
  let H := ∏ U ∈ J, (2*U.natAbs+1)
  have d : 1≤ H := Finset.one_le_prod' (fun i _ => Nat.le_add_left 1 _)
  have l (j : ℕ) (z : 0< j) : 0< F j ∧ F j≤ H^j := by
    refine ⟨prod_pos fun U h => (lucas_size (mem_erase.mp h).1 j z).1,?_⟩
    rw [show H^j=∏ U ∈ J, (2*U.natAbs+1)^j from (Finset.prod_pow J j (fun U => 2*U.natAbs+1)).symm]
    exact prod_le_prod' fun U h => (lucas_size (mem_erase.mp h).1 j z).2
  let L := 3*B.factorial
  have lp : 0< L := Nat.mul_pos (by decide) (Nat.factorial_pos B)
  obtain ⟨p,h,b,e,q,t⟩ := joint_prime F d l lp
    (dvd_mul_right 3 _) n v (3000*B.factorial) B
  have a : p≡1 [MOD L] := (ZMod.natCast_eq_natCast_iff p 1 L).mp (by simpa using e)
  refine ⟨p,⟨h,b,?_,(Nat.modEq_iff_dvd' h.one_le).mp
    (a.symm.of_dvd (dvd_mul_right 3 _)),?_⟩,t⟩
  · intro D u g
    have y := a.of_dvd ((Nat.dvd_factorial u g).trans (dvd_mul_left _ 3))
    simpa using (ZMod.natCast_eq_natCast_iff p 1 D).mpr y
  intro U z y j i v
  have w : U ∈ J := mem_erase.mpr ⟨z,mem_Icc.mpr (by omega)⟩
  exact q j i (v.trans (dvd_prod_of_mem (fun u => (lucas u j).natAbs) w))

#print axioms find
end

end ThreeCubesResearch.AP
