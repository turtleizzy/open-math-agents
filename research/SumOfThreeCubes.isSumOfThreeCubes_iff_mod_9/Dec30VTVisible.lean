import Dec30VTLog

/-! Only the degrees attached to valuations nonzero modulo three count toward the cutoff. -/
namespace ThreeCubesResearch.VT.Log

open Polynomial Finset AP
open scoped Classical

set_option maxHeartbeats 2000000

noncomputable section

variable (P : ℕ → Poly) {S T : Finset ℕ} {m : ℤ} {p : ℕ}

structure Coding (P : ℕ → Poly) (S : Finset ℕ) : Prop where
  zero : ∀ p∈S, (P p).coeff 0≠0
  pos : ∀ p∈S, 0<(P p).natDegree
  der : ∀ p∈S, derivative (P p)≠0
  cop : ∀ p∈S, ∀ q∈S, p≠q → IsCoprime (P p) (P q)

def cost (P : ℕ → Poly) (T : Finset ℕ) := ∑ p∈T, (P p).natDegree

theorem restrict (v : Coding P S) (u : T ⊆ S) : Coding P T :=
  ⟨fun p h => v.zero p (u h),fun p h => v.pos p (u h),fun p h => v.der p (u h),
   fun p h q k => v.cop p (u h) q (u k)⟩

theorem deg_den (v : Coding P S) : (den P S).natDegree=cost P S := by
  induction S using Finset.induction_on with
  | empty => simp [den,cost]
  | @insert p S h ih =>
    have a := restrict P v (subset_insert p S)
    have b := nonzero (v.zero p (mem_insert_self ..))
    have c := nonzero (base P S 0 a.zero).1
    rw [show den P (insert p S)=P p*den P S from prod_insert h,natDegree_mul b c,ih a]
    unfold cost
    rw [sum_insert h]

theorem deg_num (v : Coding P S) (y : S.Nonempty) (m : ℤ) :
    (num P S m).natDegree < cost P S := by
  induction S using Finset.induction_on with
  | empty => simp at y
  | @insert p S h ih =>
    have a := restrict P v (subset_insert p S)
    have b := v.pos p (mem_insert_self ..)
    rw [expand P S m h,show cost P (insert p S)=(P p).natDegree+cost P S from sum_insert h]
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    apply max_lt
    · apply lt_of_le_of_lt (natDegree_mul_le ..)
      rw [deg_den P a]
      exact Nat.add_lt_add_right ((natDegree_C_mul_le ..).trans_lt (natDegree_derivative_lt b.ne')) _
    rcases eq_empty_or_nonempty S with rfl|e
    · simpa [num,cost] using b
    exact (natDegree_mul_le ..).trans_lt (Nat.add_lt_add_left (ih a e) _)

theorem visible (v : Coding P S) (w : p∈S) (t : ord p m≠0) : num P S m≠0 := by
  have q : IsCoprime (P p) (den P (S.erase p)) :=
    IsCoprime.prod_right fun i h => v.cop p w i (mem_erase.mp h).2 (mem_erase.mp h).1.symm
  have y : IsCoprime (P p) (C (ord p m)) :=
    ⟨0,C ((ord p m)⁻¹),by rw [zero_mul,zero_add,←map_mul,inv_mul_cancel₀ t,map_one]⟩
  intro i
  rw [←insert_erase w,expand P _ m (notMem_erase _ _)] at i
  have u : P p∣C (ord p m)*derivative (P p)*den P (S.erase p) := by
    rw [eq_neg_of_add_eq_zero_left i]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have z := y.dvd_of_dvd_mul_left (q.dvd_of_dvd_mul_right u)
  exact (natDegree_derivative_lt (v.pos p w).ne').not_ge (natDegree_le_of_dvd z (v.der p w))

#print axioms deg_num
#print axioms visible

end

end ThreeCubesResearch.VT.Log
