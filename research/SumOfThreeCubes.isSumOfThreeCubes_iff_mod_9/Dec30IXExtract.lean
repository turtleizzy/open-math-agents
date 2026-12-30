import Mathlib

/-! Extraction of coefficients one short of a positive multiple of the characteristic. -/
namespace ThreeCubesResearch.IX.AS

open Polynomial
noncomputable section
variable {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

def cut : k[X] →+ k[X] where
  toFun f := expand k p (contract p (X * f))
  map_zero' := by
    have h : contract p (0 : k[X]) = 0 := by
      ext n
      rw [coeff_contract (Fact.out : p.Prime).ne_zero]
      simp
    rw [mul_zero,h, map_zero]
  map_add' f g := by rw [mul_add,contract_add (Fact.out : p.Prime).ne_zero,map_add]

omit [CharP k p] in
lemma cut_coeff (f : k[X]) (n : ℕ) :
    (cut p f).coeff (n*p) = (X*f).coeff (n*p) := by
  change (expand k p _).coeff _ = _
  rw [coeff_expand_mul (Fact.out : p.Prime).pos, coeff_contract (Fact.out : p.Prime).ne_zero]

omit [CharP k p] in
lemma cut_natCast_mul (f : k[X]) (a : ℕ) :
    cut p ((a:k[X])*f) = (a:k[X]) * cut p f := by
  simp only [← nsmul_eq_mul, map_nsmul]

lemma cut_pow (f g : k[X]) : cut p (f * g^p) = cut p f * g^p := by
  change expand k p (contract p (X * (f * g^p))) =
    expand k p (contract p (X * f)) * g^p
  rw [← map_frobenius_expand p g, map_expand, ← mul_assoc,
    contract_mul_expand (Fact.out : p.Prime).ne_zero, map_mul]

lemma cut_derivative (f : k[X]) : cut p (derivative f) = 0 := by
  change expand k p _ = 0
  rw [expand_eq_zero (Fact.out : p.Prime).pos]
  ext n
  rw [coeff_contract (Fact.out : p.Prime).ne_zero, coeff_zero]
  cases hn : n*p with
  | zero => simp
  | succ j =>
    rw [coeff_X_mul, coeff_derivative, ← Nat.cast_succ, show j.succ = n*p by omega, Nat.cast_mul,
      CharP.cast_eq_zero k p]
    ring

omit [CharP k p] in
lemma cut_X_sub (a : k) :
    cut p ((X-C a)^(p-1)) = X^p := by
  have hp := (Fact.out : p.Prime).pos
  have hd : ((X-C a)^(p-1)).natDegree=p-1 := by simp [natDegree_pow]
  suffices contract p (X*(X-C a)^(p-1)) = X by
    change expand k p _ = _
    rw [this, expand_X]
  ext n
  rw [coeff_contract hp.ne']
  match n with
  | 0 => simp
  | 1 =>
    rw [one_mul, coeff_X_one]
    have h := ((monic_X_sub_C a).pow (p-1)).coeff_natDegree
    rw [hd] at h
    have hh := (coeff_X_mul ((X-C a)^(p-1)) (p-1)).trans h
    rw [Nat.sub_add_cancel hp] at hh
    exact hh
  | m+2 =>
    rw [coeff_eq_zero_of_natDegree_lt, coeff_X]
    · simp
    · rw [natDegree_X_mul (pow_ne_zero _ (X_sub_C_ne_zero a)), hd, Nat.sub_add_cancel hp]
      exact lt_mul_left hp (by omega)

omit [CharP k p] in
lemma diff_product (f g : k[X]) :
    derivative (f*g)*(f*g)^(p-1) =
    derivative f*f^(p-1)*g^p+derivative g*g^(p-1)*f^p := by
  have hp := (Fact.out : p.Prime).pos
  rw [derivative_mul,mul_pow]
  conv_rhs => rw [← Nat.sub_add_cancel hp, pow_succ, pow_succ f, Nat.add_sub_cancel]
  ring

theorem cut_log [IsAlgClosed k] (f : k[X]) :
    cut p (derivative f*f^(p-1)) = X^p*(derivative f)^p := by
  have hp := (Fact.out : p.Prime).pos
  by_cases h0 : f.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h0, derivative_C]
    simp [zero_pow hp.ne']
  have hd := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h0)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root f hd.ne'
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr ha
  have hl : g.natDegree < f.natDegree := by
    have hn : g ≠ 0 := by intro h; simp [hg,h] at h0
    rw [hg,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C]; omega
  have ih := cut_log g
  rw [hg, diff_product, map_add, cut_pow, cut_pow, ih, derivative_mul, derivative_sub,
    derivative_C, derivative_X, sub_zero, one_mul, one_mul, cut_X_sub, add_pow_expChar, mul_pow]
  ring
termination_by f.natDegree

#print axioms cut_coeff
#print axioms cut_pow
#print axioms cut_derivative
#print axioms cut_log

end

end ThreeCubesResearch.IX.AS
