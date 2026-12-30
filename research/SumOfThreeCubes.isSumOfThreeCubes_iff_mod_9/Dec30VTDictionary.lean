import Dec30VTPlace

/-! A common list of coprime separable polynomials with controlled degrees. -/
namespace ThreeCubesResearch.VT.Log

open Polynomial Finset
open scoped Classical

set_option maxHeartbeats 2200000

noncomputable section

structure Book (n : ℕ) where
  P : ℕ → Poly
  code : Coding P (range n)
  small : ∀ i<n, (P i).natDegree≤ size i
  clean : ∀ i<n, IsCoprime (P i) (derivative (P i))

namespace Book

variable {n j : ℕ} (s : Book n)

def first : Book 0 :=
  ⟨fun _ => 0,by constructor <;> simp,by simp,by simp⟩

theorem next :
    ∃ Q : Poly, Q.coeff 0≠0 ∧ 0<Q.natDegree ∧ Q.natDegree≤ size n ∧ derivative Q≠0 ∧
      (∀ p∈range n, IsCoprime Q (s.P p)) ∧ IsCoprime Q (derivative Q) := by
  let d := size n
  have z : d≠0 := by unfold d size;omega
  have c : cost s.P (range n)≤n*size n := by
    calc
      _ ≤ ∑ _∈range n, size n := sum_le_sum (fun j r =>
        (s.small j (mem_range.mp r)).trans (increasing (mem_range.mp r).le))
      _ = _ := by rw [sum_const,smul_eq_mul,card_range]
  have w := nonzero (base s.P (range n) 0 s.code.zero).1
  have i : (X*den s.P (range n)).natDegree<3^d := by
    rw [natDegree_mul X_ne_zero w,natDegree_X,deg_den s.P s.code]
    exact (Nat.add_le_add_left c 1).trans_lt (room n)
  obtain ⟨x,y⟩ := fresh z _ (mul_ne_zero X_ne_zero w) i
  rw [map_mul,aeval_X] at y
  have l := IsIntegral.of_finite (ZMod 3) x
  have a := minpoly.natDegree_pos l
  have b := separable z x
  have g := minpoly.irreducible l
  refine ⟨minpoly (ZMod 3) x,minpoly.coeff_zero_ne_zero l (left_ne_zero_of_mul y),a,
    (minpoly.natDegree_le (A:=ZMod 3) x).trans_eq (GaloisField.finrank 3 z),b,?_,?_⟩
  · intro p k
    apply g.coprime_iff_not_dvd.mpr
    intro h
    apply right_ne_zero_of_mul y
    exact (minpoly.isIntegrallyClosed_dvd_iff l _).mpr (h.trans (dvd_prod_of_mem s.P k))
  exact g.coprime_iff_not_dvd.mpr fun h =>
    (natDegree_derivative_lt a.ne').not_ge (natDegree_le_of_dvd h b)

theorem extend : ∃ b : Book (n+1), ∀ i<n, b.P i=s.P i := by
  obtain ⟨Q,a,b,c,d,e,v⟩ := s.next
  have y : Coding (Function.update s.P n Q) (range (n+1)) := by
    rw [range_add_one]
    exact add notMem_range_self s.code a b d e
  refine ⟨⟨_,y,?_,?_⟩,?_⟩
  · intro i r
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ r) with u|rfl
    · rw [Function.update_of_ne u.ne];exact s.small _ u
    rw [Function.update_self];exact c
  · intro i r
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ r) with u|rfl
    · rw [Function.update_of_ne u.ne];exact s.clean _ u
    rw [Function.update_self];exact v
  intro i r
  exact Function.update_of_ne r.ne _ _

def build : (n : ℕ) → Book n
  | 0 => first
  | n+1 => Classical.choose (build n).extend

theorem agree (h : j≤n) {i : ℕ} (e : i<j) : (build n).P i=(build j).P i := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have q : (build (n+1)).P i=(build n).P i :=
      Classical.choose_spec (build n).extend i (e.trans_le h)
    exact q.trans ih

end Book

def dictionary (n : ℕ) := (Book.build (n+1)).P n

theorem same {i n : ℕ} (h : i<n) : dictionary i=(Book.build n).P i :=
  (Book.agree h (Nat.lt_succ_self i)).symm

theorem coprime {i j : ℕ} (l : i≠j) : IsCoprime (dictionary i) (dictionary j) := by
  let n := i+j+1
  have y : i<n := by unfold n;omega
  have z : j<n := by unfold n;omega
  rw [same y,same z]
  exact (Book.build n).code.cop _ (mem_range.mpr y) _ (mem_range.mpr z) l

theorem properties (i : ℕ) :
    (dictionary i).coeff 0≠0 ∧ 0<(dictionary i).natDegree ∧ (dictionary i).natDegree≤ size i ∧
      derivative (dictionary i)≠0 ∧ IsCoprime (dictionary i) (derivative (dictionary i)) := by
  let s := Book.build (i+1)
  have h := Nat.lt_succ_self i
  have e := mem_range.mpr h
  exact ⟨s.code.zero _ e,s.code.pos _ e,s.small _ h,s.code.der _ e,s.clean _ h⟩

#print axioms coprime
#print axioms properties

end

end ThreeCubesResearch.VT.Log
