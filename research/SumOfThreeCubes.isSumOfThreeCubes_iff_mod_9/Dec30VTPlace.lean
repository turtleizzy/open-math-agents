import Dec30VTDiff

/-! Divisibility at each place descends to the numerator on the exact support.
Pairwise coprime places give an additive bound on the number of tests passed. -/
namespace ThreeCubesResearch.VT.Log

open Polynomial Finset AP CubeDetect
open scoped Classical

set_option maxHeartbeats 2100000

noncomputable section

variable {B : Poly} {S T : Finset ℕ} {m : ℤ} {P : ℕ → Poly}

theorem outside_support (P : ℕ → Poly) (m : ℤ) (h : Disjoint T (WT.support m)) :
    num P (T ∪ WT.support m) m=den P T*num P (WT.support m) m := by
  induction T using Finset.induction_on with
  | empty => simp [den]
  | @insert p T y ih =>
    rw [disjoint_insert_left] at h
    have w : p∉T ∪ WT.support m := by simp [y,h.1]
    have k : ord p m=0 := not_ne_iff.mp (mt present.mpr h.1)
    rw [insert_union,expand P _ m w,k,map_zero,zero_mul,zero_mul,zero_add,ih h.2,
      show den P (insert p T)=P p*den P T from prod_insert y,mul_assoc]

theorem receives (c : WT.support m ⊆ S) (l : 0<B.natDegree)
    (q : IsCoprime B (derivative B)) (w : ∀ p∈S, IsCoprime B (P p))
    (h : ∀ i : ℕ, i<2*B.natDegree → residue P S B i m=0) :
    B^3∣num P (WT.support m) m := by
  have g : (S \ WT.support m) ∪ WT.support m=S := sdiff_union_of_subset c
  have y := outside_support P m (T:=S \ WT.support m) sdiff_disjoint
  rw [g] at y
  have d := deepen m q w (read l h)
  rw [y] at d
  have t : IsCoprime B (den P (S \ WT.support m)) :=
    IsCoprime.prod_right fun p i => w p (mem_sdiff.mp i).1
  exact t.pow_left.dvd_of_dvd_mul_left d

theorem occupied (B : ℕ → Poly) (v : Coding P (WT.support m)) (z : Noncube m)
    (l : ∀ i∈T, B i≠0) (q : ∀ i∈T, ∀ j∈T, i≠j → IsCoprime (B i) (B j))
    (h : ∀ i∈T, B i ^ 3∣num P (WT.support m) m) :
    3*(∑ i∈T, (B i).natDegree) < cost P (WT.support m) := by
  have k : (∏ i∈T, B i^3)∣num P (WT.support m) m :=
    prod_dvd_of_coprime (fun i u j w a => (q i u j w a).pow) h
  obtain ⟨p,w⟩ := not_empty z
  have t := natDegree_le_of_dvd k (visible P v w (present.mp w))
  rw [natDegree_prod _ _ (fun i r => pow_ne_zero 3 (l i r))] at t
  simp only [natDegree_pow,←mul_sum] at t
  exact t.trans_lt (deg_num P v (not_empty z) m)

#print axioms receives
#print axioms occupied

end

end ThreeCubesResearch.VT.Log
