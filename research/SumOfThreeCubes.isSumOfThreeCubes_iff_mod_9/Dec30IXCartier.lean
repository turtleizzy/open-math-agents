import Mathlib

/-! The coefficient formula for the degree-two level section test at 37. -/
namespace ThreeCubesResearch.IX.PC

open Polynomial
abbrev F := ZMod 37

noncomputable def branch (A B : F) : F[X] :=
  X - X ^ 3 * (C A * X + C B)^3

private lemma power (A B : F) (n h : ℕ) :
    ((C A * X + C B)^n).coeff h =
    A^h * B^(n-h) * (Nat.fast_choose n h : F) := by
  rw [add_pow, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, ← C_eq_natCast, mul_pow, ← C_pow, coeff_mul_C,
    coeff_C_mul, Nat.choose_eq_fast_choose]
  rw [Finset.sum_eq_single h, coeff_X_pow_self, mul_one]
  · intro i _ hi
    simp [coeff_X_pow, hi.symm]
  · simp only [not_lt, Finset.mem_range, ←Nat.choose_eq_fast_choose]
    intro hn
    rw [Nat.choose_eq_zero_of_lt hn, Nat.cast_zero, mul_zero]

def entry (A B : F) (h : ℕ) : F :=
  ∑ k ∈ Finset.range 25,
    if 24+2*k ≤ h then
      let m := h - (24+2*k)
      (-1:F)^k * ((A^m * B^(3*k-m) * (Nat.fast_choose (3*k) m : F))) *
        (Nat.fast_choose 24 k : F)
    else 0

theorem formula (A B : F) (h : ℕ) :
    ((branch A B)^24).coeff h = entry A B h := by
  unfold branch entry
  rw [sub_eq_add_neg, add_comm, add_pow, ← lcoeff_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ 24 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [lcoeff_apply, neg_eq_neg_one_mul (X^3 * (C A*X+C B)^3)]
  simp only [mul_pow, ← C_eq_natCast,
    coeff_mul_C, ←pow_mul, Nat.choose_eq_fast_choose]
  have e : (-1 : F[X])^k * (X^(3*k) * (C A*X+C B)^(3*k)) * X^(24-k) =
      C ((-1 : F)^k) * (X^(24+2*k) * (C A * X + C B)^(3*k)) := by
    rw [show 24+2*k = 3*k+(24-k) by omega, pow_add, C_pow, map_neg, map_one]
    ring
  rw [e, coeff_C_mul, coeff_X_pow_mul', power]
  split <;> simp

#print axioms formula

private def det (h : ℕ → F) : F :=
  let a := h 36 - 11
  let b := h 35
  let c := h 34
  let d := h 73
  let e := h 72 - 11
  let f := h 71
  let g := h 110
  let i := h 109
  let j := h 108 - 11
  a*(e*j-f*i)-b*(d*j-f*g)+c*(d*i-e*g)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem test : ∀ u : F, det (entry (u^2) u) ≠ 0 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem testZero : det (entry 1 0) ≠ 0 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
private theorem testLine : ∀ u : F, entry 0 u 36 ≠ 11 := by decide +kernel

theorem line (B : F) : ((branch 0 B)^24).coeff 36 ≠ 11 := by
  rw [formula]
  exact testLine B

theorem diagonal : ((-1 : F)^12 * (Nat.fast_choose 24 12 : F)) = 11 := by decide +kernel
#print axioms test
#print axioms testZero
#print axioms line
#print axioms diagonal


local instance : Fact (Nat.Prime 37) := ⟨by decide⟩

private theorem invert {a b c d e f g i j x y z : F}
    (h : a*(e*j-f*i)-b*(d*j-f*g)+c*(d*i-e*g) ≠ 0)
    (h₁ : a*x+b*y+c*z=0) (h₂ : d*x+e*y+f*z=0) (h₃ : g*x+i*y+j*z=0) :
    x=0 ∧ y=0 ∧ z=0 := by
  refine ⟨(mul_eq_zero.mp ?_).resolve_left h,
    (mul_eq_zero.mp ?_).resolve_left h, (mul_eq_zero.mp ?_).resolve_left h⟩
  · linear_combination (e*j-f*i)*h₁ + (c*i-b*j)*h₂ + (b*f-c*e)*h₃
  · linear_combination (f*g-d*j)*h₁ + (a*j-c*g)*h₂ + (c*d-a*f)*h₃
  · linear_combination (d*i-e*g)*h₁ + (b*g-a*i)*h₂ + (a*e-b*d)*h₃

theorem no_kernel (A B x y z : F)
    (hn : A = B^2 ∨ (A=1 ∧ B=0)) :
    let h := ((branch A B)^24).coeff
    h 36*x+h 35*y+h 34*z=11*x → h 73*x+h 72*y+h 71*z=11*y →
      h 110*x+h 109*y+h 108*z=11*z → x=0 ∧ y=0 ∧ z=0 := by
  intro h h₁ h₂ h₃
  have hd : det h ≠ 0 := by
    simp only [h, show ((branch A B)^24).coeff = entry A B from funext (formula A B)]
    rcases hn with rfl | ⟨rfl,rfl⟩
    · exact test B
    · exact testZero
  unfold det at hd
  dsimp only at hd
  apply invert hd
  · linear_combination h₁
  · linear_combination h₂
  · linear_combination h₃

theorem normalize (A B : F) (ha : A ≠ 0) :
    ∃ u : F, u ≠ 0 ∧ (A*u^5 = (B*u^2)^2 ∨ (A*u^5 = 1 ∧ B*u^2 = 0)) := by
  by_cases hb : B=0
  · refine ⟨A^7,pow_ne_zero _ ha,Or.inr ⟨?_,by rw [hb, zero_mul]⟩⟩
    have hpow : ∀ a : F, a≠0 → a^36=1 := by decide +kernel
    convert hpow A ha using 1
    ring
  · refine ⟨B^2/A,div_ne_zero (pow_ne_zero _ hb) ha,Or.inl ?_⟩
    field_simp

#print axioms no_kernel
#print axioms normalize

end ThreeCubesResearch.IX.PC
