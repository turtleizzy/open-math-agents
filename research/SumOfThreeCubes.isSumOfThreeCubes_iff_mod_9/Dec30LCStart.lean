import Dec30LCApart

/-! At a parent modulus the cubic test of a small lift has boundedly many distinct prime factors. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

open Stride FX.Mesh DyadicCount

variable {q p w : ℕ} {n z : ℤ} {T : ℕ → Vec} {X Y Z : Vec}

open SCrit SCrit.Dyadic

variable {A₀ : Finset α} {base : α → ℕ} {E : Finset ℕ} {N Q : ℕ}

open SumOfThreeCubes

variable {P : Finset ℕ} {u : ℕ}

theorem Tiny.project (x : Tiny h (b*p) X) (le : p ≤ 2^u) (a : k+u ≤ h) :
    Tiny k b X := by
  have r : ((↑(b*p:ℕ)):ℤ)^4 ≤ ((2:ℤ)^u*b)^4 := by
    exact_mod_cast Nat.pow_le_pow_left ((Nat.mul_comm b p).le.trans (Nat.mul_le_mul_right _ le)) 4
  have s := sz_nonneg X
  have w : (2:ℤ)^(4*(k+u))*sz X^3 ≤ ((2:ℤ)^u*b)^4 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
      (Nat.mul_le_mul_left 4 a)) (by positivity)).trans (x.trans r)
  rw [mul_add (4:ℕ),pow_add,mul_comm (4:ℕ) u,pow_mul (2:ℤ) u 4,mul_comm ((2:ℤ)^(4*k)),
    mul_assoc,mul_pow] at w
  exact le_of_mul_le_mul_left w (by positivity)

theorem Tiny.cubic (x : Tiny k b X) :
    |cube X-n| ≤ 3*(b:ℤ)^4+|n| := by
  have s := sz_nonneg X
  have r : sz X^3 ≤ (b:ℤ)^4 :=
    (le_mul_of_one_le_left (by positivity : 0 ≤ sz X^3) (one_le_pow₀ (by decide : (1:ℤ) ≤ 2))).trans x
  have a (i : Fin 3) : |X i^3| ≤ (b:ℤ)^4 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (coord _ _) 3).trans r
  apply (abs_sub _ _).trans
  apply add_le_add_left
  unfold cube
  apply (abs_add_le _ _).trans
  have y := abs_add_le (X 0^3) (X 1^3)
  linarith only [a 0,a 1,a 2,y]

theorem prime_count (pr : primes P) (nz : z ≠ 0)
    (l : |z| ≤ 2^L) (d : ∀ p ∈ P, (p:ℤ) ∣ z) : P.card ≤ L := by
  have r : (modAt 1 P:ℤ)^1 ∣ z := merge_moduli (by decide) pr (by simp)
    (fun p h => by simpa using d p h)
  rw [pow_one] at r
  have v : modAt 1 P ∣ z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr r
  have u : z.natAbs ≤ 2^L := by
    rw [←Int.natCast_natAbs] at l
    exact_mod_cast l
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  apply le_trans _ ((Nat.le_of_dvd (Int.natAbs_pos.mpr nz) v).trans u)
  rw [modAt,one_mul,←prod_const]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p h => (pr p h).two_le)

#print axioms Tiny.project
#print axioms Tiny.cubic
#print axioms prime_count

end
end ThreeCubesResearch.LC
