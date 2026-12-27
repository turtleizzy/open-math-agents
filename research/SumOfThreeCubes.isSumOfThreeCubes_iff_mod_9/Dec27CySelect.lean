import Dec27CyMove

/-! One residue class kills arbitrary powers of both denominators simultaneously. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

open Unscaled

variable {n S m q : ℤ} {A B C : Vec ℤ}

def Tune (n S m : ℤ) (A B C : Vec ℤ) :=
  ∀ (v : ℤ) (k : ℕ), ∃ r : ℤ, ∀ t : ℤ,
    current n S m A B C t ≡ v [ZMOD (N n A*N n B)^k] ↔
    t ≡ r [ZMOD (N n A*N n B)^k]

theorem tune (p : triple n A B C=base S 1) (nq : N n A*N n B≠0)
    (cp : IsCoprime (3*m*n) (N n A*N n B)) : Tune n S m A B C := by
  intro v k
  have U := unit_current p rfl nq cp
  obtain ⟨t,ht⟩ := U.all v k
  have h : v ≡ current n S m A B C t [ZMOD (N n A*N n B)^k] :=
    Int.modEq_iff_dvd.mpr ht
  exact ⟨t,fun u => (show current n S m A B C u ≡ v [ZMOD (N n A*N n B)^k] ↔
      current n S m A B C u ≡ current n S m A B C t [ZMOD (N n A*N n B)^k] from
    ⟨fun e => e.trans h,fun e => e.trans h.symm⟩).trans (U.same u t k)⟩

def Total (S m q t : ℤ) := S+q*(m*t)

theorem retain (h : Result n m S A B C) (nq : N n A*N n B≠0) (t : ℤ) :
    Result n m (Total S m (N n A*N n B) t) A B (vary n A B C (m*t)) := by
  refine ⟨vary_prod h.product _,h.unitA,h.unitB,?_⟩
  change m ∣ current n S m A B C t
  rw [current_eq h.product rfl nq]
  exact dvd_add h.mod (dvd_mul_of_dvd_left (dvd_mul_right ..) _)

theorem cancel_both (h : Result n m S A B C) (ht : Tune n S m A B C)
    (cp : IsCoprime m (N n A*N n B)) (nq : N n A*N n B≠0) (k : ℕ) :
    ∃ r : ℤ, ∀ j : ℤ, let q := N n A*N n B
                     let t := r+q^k*j
                     m*q^k ∣ current n S m A B C t := by
  obtain ⟨r,hr⟩ := ht 0 k
  refine ⟨r, fun j => ?_⟩
  dsimp
  refine cp.pow_right.mul_dvd (retain h nq _).mod ?_
  apply Int.modEq_zero_iff_dvd.mp
  exact (hr _).mpr (Int.modEq_iff_dvd.mpr ⟨-j,by ring⟩)

#print axioms tune
#print axioms cancel_both

end
end ThreeCubesResearch.CycleMatrix
