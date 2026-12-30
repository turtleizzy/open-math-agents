import Dec30VTRange

/-! Encoding prime valuations by the numerator of a logarithmic derivative in characteristic three. -/
namespace ThreeCubesResearch.VT.Log

open Polynomial Finset AP
open scoped Classical

set_option maxHeartbeats 2000000

noncomputable section

abbrev Poly := (ZMod 3)[X]

variable (P : ℕ → Poly) (S : Finset ℕ) (m : ℤ) {p : ℕ}

def den := ∏ p∈S, P p

def num := ∑ p∈S, C (ord p m)*derivative (P p)*den P (S.erase p)

def powers := ∏ p∈S, (P p)^m.natAbs.factorization p

theorem expand (h : p∉S) :
    num P (insert p S) m = C (ord p m)*derivative (P p)*den P S + P p*num P S m := by
  unfold num
  rw [sum_insert h,erase_insert h,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i k
  have l : i≠p := by intro t;rw [t] at k;exact h k
  rw [erase_insert_of_ne l.symm,den,prod_insert (show p∉S.erase i by simp [h])]
  unfold den
  ring

theorem mark (i : ℕ) : Mark (fun n => (num P S n).coeff i) := by
  intro a b x y
  have t : num P S (a*b)=num P S a+num P S b := by
    unfold num
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [ord_mark j _ _ x y,map_add]
    ring
  dsimp only
  rw [t,coeff_add]

theorem identity :
    derivative (powers P S m)*den P S=powers P S m*num P S m := by
  induction S using Finset.induction_on with
  | empty => simp [powers,den,num]
  | @insert p S h ih =>
    have w : powers P (insert p S) m=(P p)^m.natAbs.factorization p*powers P S m := prod_insert h
    have k : den P (insert p S)=P p*den P S := prod_insert h
    rw [w,k,expand P S m h,derivative_mul,derivative_pow]
    unfold ord
    cases m.natAbs.factorization p with
    | zero => simp only [Nat.cast_zero,map_zero,pow_zero];linear_combination P p*ih
    | succ j =>
      rw [Nat.add_sub_cancel,pow_succ (P p) j]
      linear_combination (P p)^j*P p^2*ih

theorem nonzero {Q : Poly} (h : Q.coeff 0≠0) : Q≠0 := by
  intro t
  exact h (by simp [t])

theorem base (h : ∀ p∈S, (P p).coeff 0≠0) :
    (den P S).coeff 0≠0 ∧ (powers P S m).coeff 0≠0 := by
  unfold den powers
  rw [coeff_zero_prod,coeff_zero_prod]
  refine ⟨prod_ne_zero_iff.mpr h,prod_ne_zero_iff.mpr ?_⟩
  intro p i
  change constantCoeff (P p ^ m.natAbs.factorization p)≠0
  rw [map_pow]
  exact pow_ne_zero _ (h p i)

theorem index (h : ∀ p∈S, (P p).coeff 0≠0) (k : num P S m≠0) :
    ¬3∣(num P S m).natTrailingDegree+1 := by
  obtain ⟨u,v⟩ := base P S m h
  have y := nonzero v
  have z := nonzero u
  have e := identity P S m
  have t := left_ne_zero_of_mul (e.trans_ne (mul_ne_zero y k))
  have l : (derivative (powers P S m)).natTrailingDegree=(num P S m).natTrailingDegree := by
    have q := congrArg natTrailingDegree e
    rw [natTrailingDegree_mul t z,natTrailingDegree_mul y k,
      natTrailingDegree_eq_zero.mpr (.inr u),natTrailingDegree_eq_zero.mpr (.inr v),
      add_zero,zero_add] at q
    exact q
  intro w
  apply coeff_natTrailingDegree_ne_zero.mpr t
  rw [coeff_derivative,l,←Nat.cast_succ,(ZMod.natCast_eq_zero_iff _ 3).mpr w,mul_zero]

#print axioms mark
#print axioms identity
#print axioms index

end

end ThreeCubesResearch.VT.Log
