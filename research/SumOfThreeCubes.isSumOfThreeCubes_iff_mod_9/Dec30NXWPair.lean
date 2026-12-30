import Dec30NXWRigid
import Dec30NXTorSquare

/-! The top-degree terms of a polynomial family on the toric cubic cancel in a pair. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace RigidCube

variable {A B C D : ℚ[X]} {m : ℕ}

def Pair (A B : ℚ[X]) : Prop :=
  0<A.natDegree ∧ A.natDegree=B.natDegree ∧ A.leadingCoeff+B.leadingCoeff=0

theorem not_three (e : A*B*C=D^3)
    (v : A.leadingCoeff+B.leadingCoeff+C.leadingCoeff=0)
    (a : A≠0) (b : B≠0) (c : C≠0) : False := by
  have q : A.leadingCoeff*B.leadingCoeff*C.leadingCoeff=D.leadingCoeff^3 := by
    rw [← leadingCoeff_mul,← leadingCoeff_mul,e,leadingCoeff_pow]
  have d : D.leadingCoeff≠0 := by
    have h := mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr a)
      (leadingCoeff_ne_zero.mpr b)) (leadingCoeff_ne_zero.mpr c)
    rw [q] at h
    exact fun i => h (by rw [i];simp)
  have t := leadingCoeff_ne_zero.mpr c
  apply Toric.nonsquare_rat (y:=(A.leadingCoeff-B.leadingCoeff)/C.leadingCoeff) (div_ne_zero d t)
  field_simp
  linear_combination -4*q + (A.leadingCoeff+B.leadingCoeff-C.leadingCoeff)*C.leadingCoeff*v

theorem pair_at (hm : 0 < m) (i : A.natDegree=m) (j : B.natDegree=m)
    (k : C.natDegree < m) (s : A.coeff m+B.coeff m+C.coeff m=0) : Pair A B := by
  refine ⟨by omega,by omega,?_⟩
  unfold leadingCoeff
  rw [i,j]
  rw [coeff_eq_zero_of_natDegree_lt k,add_zero] at s
  exact s

theorem pair_top (e : A*B*C=D^3)
    (h : (A+B+C).natDegree < max A.natDegree (max B.natDegree C.natDegree)) :
    Pair A B ∨ Pair B C ∨ Pair C A := by
  let m := max A.natDegree (max B.natDegree C.natDegree)
  change (A+B+C).natDegree < m at h
  have p : 0 < m := by omega
  have aa : A.natDegree ≤ m := by unfold m;omega
  have bb : B.natDegree ≤ m := by unfold m;omega
  have cc : C.natDegree ≤ m := by unfold m;omega
  have r : A.natDegree=m ∨ B.natDegree=m ∨ C.natDegree=m := by unfold m;omega
  have nz (P : ℚ[X]) (hn : P.natDegree=m) : P≠0 := by
    intro u
    rw [u,natDegree_zero] at hn
    omega
  have cy (P : ℚ[X]) (hn : P.natDegree=m) : P.coeff m≠0 := by
    have l := leadingCoeff_ne_zero.mpr (nz P hn)
    unfold leadingCoeff at l
    rwa [hn] at l
  have s : A.coeff m+B.coeff m+C.coeff m=0 := by
    simpa only [coeff_add] using coeff_eq_zero_of_natDegree_lt h
  by_cases i : A.natDegree=m
  · by_cases j : B.natDegree=m
    · by_cases k : C.natDegree=m
      · exfalso
        apply not_three e _ (nz _ i) (nz _ j) (nz _ k)
        unfold leadingCoeff
        rwa [i,j,k]
      exact Or.inl (pair_at p i j (by omega) s)
    have k : C.natDegree=m := by
      by_contra z
      rw [coeff_eq_zero_of_natDegree_lt (show B.natDegree < m by omega),
        coeff_eq_zero_of_natDegree_lt (show C.natDegree < m by omega)] at s
      exact cy _ i (by simpa using s)
    exact Or.inr (Or.inr (pair_at (C:=B) p k i (by omega) (by linear_combination s)))
  have z := coeff_eq_zero_of_natDegree_lt (show A.natDegree < m by omega)
  have j : B.natDegree=m := by
    by_contra u
    have k : C.natDegree=m := by omega
    rw [z,coeff_eq_zero_of_natDegree_lt (show B.natDegree < m by omega)] at s
    exact cy _ k (by simpa using s)
  have k : C.natDegree=m := by
    by_contra u
    rw [z,coeff_eq_zero_of_natDegree_lt (show C.natDegree < m by omega)] at s
    exact cy _ j (by simpa using s)
  exact Or.inr (Or.inl (pair_at (C:=A) p j k (by omega) (by linear_combination s)))

#print axioms not_three
#print axioms pair_top
end RigidCube

end ThreeCubesResearch.NX
