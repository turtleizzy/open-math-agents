import Dec30IXWronskian

/-! The missing coefficient in a sum of two cubes over a rational function field. -/
namespace ThreeCubesResearch.IX.AS

open Polynomial
noncomputable section
variable {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

open Finset

omit [Fact p.Prime] in
lemma miss (h d i : ℕ) (hh : 0<h) (hp : p=3*h+1) (hi : i≤2*h)
    (hle : 1+p*i+(2*h-i) ≤ (d+1)*p) :
    d < (d+1)*p-(1+p*i+(2*h-i)) := by
  have il : i ≤ d := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    nlinarith
  have := Nat.mul_le_mul_left (p-1) il
  rw [show p-1=3*h by omega] at this
  have h1 : d + (1+p*i+(2*h-i)) < (d+1)*p := by
    have := Nat.sub_add_cancel hi
    nlinarith
  omega

omit [CharP k p] in
lemma gap (h : ℕ) (hp : p=3*h+1) (H : k[X]) :
    (cut p (H*(X^p-X)^(2*h))).coeff ((H.natDegree+1)*p)=0 := by
  have hh : 0<h := by have := (Fact.out : p.Prime).two_le; omega
  rw [cut_coeff, sub_eq_add_neg, add_pow, mul_sum, mul_sum, finsetSum_coeff]
  refine sum_eq_zero fun i hi => ?_
  have hi' : i≤2*h := by have := mem_range.mp hi; omega
  have eq : X * (H * ((X^p)^i*(-X)^(2*h-i)*((2*h).choose i:k[X]))) =
      H * X^(1+p*i+(2*h-i)) * C ((-1:k)^(2*h-i)) * ((2*h).choose i:k[X]) := by
    rw [map_pow,map_neg,map_one,neg_pow, pow_add, pow_add]
    ring
  rw [eq,coeff_mul_natCast,coeff_mul_C,coeff_mul_X_pow']
  split_ifs with hd
  · rw [coeff_eq_zero_of_natDegree_lt (miss p h _ i hh hp hi' hd)]
    simp
  · simp

theorem vanish (h : ℕ) (hp : p=3*h+1) (H : k[X])
    (he : cut p (H*(X^p-X)^(2*h))=((2*h).choose h:k[X])*(X^p*H^p)) :
    H=0 := by
  by_contra hn
  have h1 := gap p h hp H
  rw [he] at h1
  have h2 := weight (k:=k) p h hp
  have h3 := mul_ne_zero (pow_ne_zero p (X_ne_zero : (X:k[X])≠0)) (pow_ne_zero p hn)
  have h4 := leadingCoeff_ne_zero.mpr (mul_ne_zero h2 h3)
  rw [leadingCoeff,natDegree_mul h2 h3,natDegree_natCast,zero_add,
    natDegree_mul (pow_ne_zero p X_ne_zero) (pow_ne_zero p hn),natDegree_X_pow,natDegree_pow,
    show p+p*H.natDegree=(H.natDegree+1)*p by ring] at h4
  exact h4 h1

theorem wr_zero [IsAlgClosed k] (h : ℕ) (hp : p=3*h+1) (A B D H : k[X]) (hd : D≠0)
    (he : A^3+B^3=(X^p-X)*D^3) (hw : wronskian A B=H*D^2) : wronskian A B=0 := by
  have hie := isolate p h hp A B
  rw [hw,he] at hie
  have heq : H*D^2*((X^p-X)*D^3)^(2*h)=H*(X^p-X)^(2*h)*(D^2)^p := by
    rw [mul_pow, hp]
    ring
  rw [heq,cut_pow,mul_pow,←mul_assoc,←mul_assoc] at hie
  have hs := mul_right_cancel₀ (pow_ne_zero p (pow_ne_zero 2 hd)) hie
  rw [hw,vanish p h hp H (by rw [hs,mul_assoc]),zero_mul]

#print axioms gap
#print axioms vanish
#print axioms wr_zero

end

end ThreeCubesResearch.IX.AS
