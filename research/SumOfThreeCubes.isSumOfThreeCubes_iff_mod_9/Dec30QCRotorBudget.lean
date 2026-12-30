import Dec30QCRotorSurface

/-! One fixed bound for the cubic cost of each projection. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable {k m : ℕ} {ε : ℝ}


open Stride DyadicCount FX.Mesh RootBarrier
variable {n D C : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {J B Y r p q : ℕ}


variable {Q : ℕ} {x y : ℤ}

def Cost (D : ℤ) (A : Vec) (x y : ℤ) (Z : Vec) :=
  3*(x*(A-D • Z) 1+y*(A-D • Z) 2)

theorem cost_bound (D : ℤ) (A Z : Vec) (hx : |x| ≤ (Q:ℤ)*Y) (hy : |y| ≤ (Q:ℤ)*Y) :
    |Cost D A x y Z| ≤ 6*Q*sz (A-D • Z)*Y := by
  let W := A-D • Z
  rw [Cost,abs_mul,abs_of_pos (by decide : (0:ℤ) < 3)]
  have bx : |x*W 1| ≤ (Q:ℤ)*Y*sz W := by
    rw [abs_mul]
    exact mul_le_mul hx (coord _ _) (abs_nonneg _) (by positivity)
  have by' : |y*W 2| ≤ (Q:ℤ)*Y*sz W := by
    rw [abs_mul]
    exact mul_le_mul hy (coord _ _) (abs_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add bx by'))
    (by decide : (0:ℤ) ≤ 3)).trans_eq (by unfold W; ring)

structure Budget (F : ℕ → Vec) (D : ℤ) (A : Vec) (Q : ℕ) (C : ℤ) (J : ℕ) : Prop where
  nonneg : 0 ≤ C
  plane : ∀ q : ℕ, J < q → |Plane D A (F q)|^3 ≤ C*(q:ℤ)^4
  cost : ∀ q : ℕ, J < q → ∀ (Y : ℕ) (x y : ℤ),
    |x| ≤ (Q:ℤ)*Y → |y| ≤ (Q:ℤ)*Y → |Cost D A x y (F q)|^3 ≤ C*Y^3*(q:ℤ)^4

theorem stretch (s : Slow 1 3 F) (D : ℤ) (A : Vec) :
    ∃ C : ℤ, 0 ≤ C ∧ ∃ J : ℕ, ∀ q : ℕ, J < q → sz (A-D • F q)^3 ≤ C*(q:ℤ)^4 := by
  obtain ⟨K,N,h⟩ := s
  have := sz_nonneg A
  refine ⟨8*(sz A^3+|D|^3*|K|),by positivity,N,fun q hq => ?_⟩
  have ba : sz A^3 ≤ sz A^3*(q:ℤ)^4 := le_mul_of_one_le_right
    (by positivity) (one_le_pow₀ (by omega))
  have bq : sz (F q)^3 ≤ |K| *(q:ℤ)^4 := (h q hq).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have bd : sz (A-D • F q)^3 ≤ 8*(sz A^3+sz (D • F q)^3) := by
    exact_mod_cast cubic_bound (a:=(sz (A-D • F q):ℝ)) (b:=(sz A:ℝ)) (c:=(sz (D • F q):ℝ))
      (by exact_mod_cast sz_nonneg _) (by exact_mod_cast sz_nonneg _)
      (by exact_mod_cast sz_nonneg _) (by exact_mod_cast sub_sz _ _)
  rw [sc_sz,mul_pow] at bd
  linarith [mul_le_mul_of_nonneg_left bq (by positivity : 0 ≤ |D|^3)]

theorem Budget.exists (s : Slow 1 3 F) (D : ℤ) (A : Vec) (Q : ℕ) :
    ∃ C J, Budget F D A Q C J := by
  obtain ⟨K,hK,N,h⟩ := stretch s D A
  let L := 9*sz (Grad A)+6*Q
  have l : 9*sz (Grad A) ≤ L := by unfold L; omega
  have r : 6*(Q:ℤ) ≤ L := by have := sz_nonneg (Grad A); unfold L; omega
  have p : 0 ≤ L := by omega
  refine ⟨L^3*K,N,by positivity,fun q hq => ?_,fun q hq Y x y hx hy => ?_⟩
  · have b := (plane_bound D A (F q)).trans
      (mul_le_mul_of_nonneg_right l (sz_nonneg _))
    apply (pow_le_pow_left₀ (abs_nonneg _) b 3).trans
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h q hq) (by positivity)
  · have b := (cost_bound D A (F q) hx hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r (sz_nonneg _))
        (Int.natCast_nonneg _))
    apply (pow_le_pow_left₀ (abs_nonneg _) b 3).trans
    rw [mul_pow,mul_pow,show L^3*K*(Y:ℤ)^3*q^4=L^3*(K*q^4)*Y^3 by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h q hq)
      (by positivity)) (by positivity)

#print axioms Budget.exists

end
end Rotor

end ThreeCubesResearch.QC
