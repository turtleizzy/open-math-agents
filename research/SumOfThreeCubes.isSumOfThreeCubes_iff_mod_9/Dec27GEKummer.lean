import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
A binary quartic obstruction on the pair-sum cubic. A normalized
Kummer representative at one rational abscissa cannot be reused at
a rational point if the starting discriminant has an odd valuation
away from the abscissa, the pair sum, two and three.
-/

namespace ThreeCubesResearch.GEKummer

variable {q : ℕ} [Fact q.Prime] {a b c p s t m : ℚ}

theorem quartic {D : ℚ} (hd : D = 8*s^3+6*p*m)
    (hz : 2*a*b+D*c^2 = 2*s*(b^2+2*a*c))
    (hl : a^2+2*D*b*c-2*s*(2*a*b+D*c^2) = m)
    (ht : t = b-2*s*c) :
    m*t^2=3*(3*(c^2*m*p)^2+6*(c^2*m*p)*(s*t^2)+4*(c*m*p*t^3) - (s*t^2)^2) := by
  have ha : a*t = s*t^2+4*s^2*c*t-3*p*m*c^2 := by
    rw [ht]
    linear_combination hz/2-c^2*hd/2
  have hb : m*t^2=(a*t)^2 + 2*(8*s^3+6*p*m)*(t+2*s*c)*c*t^2 -
      2*s*(2*(a*t)*(t+2*s*c)*t+(8*s^3+6*p*m)*c^2*t^2) := by
    rw [ht, ← hd]
    linear_combination -(b-2*s*c)^2*hl
  rw [hb, ha]
  ring

private theorem low {A B : ℚ} (na : A ≠ 0) (nb : B ≠ 0)
    (h : padicValRat q A < padicValRat q B) :
    A + B ≠ 0 ∧ padicValRat q (A+B) = padicValRat q A := by
  have nz : A+B ≠ 0 := by
    intro e
    rw [add_eq_zero_iff_eq_neg.mp e, padicValRat.neg] at h
    exact lt_irrefl _ h
  exact ⟨nz,padicValRat.add_eq_of_lt nz na nb h⟩

private theorem low4 {A B C D : ℚ}
    (na : A ≠ 0) (nb : B ≠ 0) (nc : C ≠ 0) (nd : D ≠ 0)
    (h : padicValRat q A < padicValRat q B)
    (j : padicValRat q A < padicValRat q C)
    (k : padicValRat q A < padicValRat q D) :
    A+B+C+D ≠ 0 ∧ padicValRat q (A+B+C+D) = padicValRat q A := by
  obtain ⟨nab, hab⟩ := low na nb h
  obtain ⟨nabc, habc⟩ := low nab nc (hab.symm ▸ j : padicValRat q (A+B) < padicValRat q C)
  rw [hab] at habc
  obtain ⟨n, v⟩ := low nabc nd (habc.symm ▸ k : padicValRat q (A+B+C) < padicValRat q D)
  exact ⟨n, v.trans habc⟩

private theorem quarticValue {A B C : ℚ}
    (v₃ : padicValRat q 3 = 0) (v₄ : padicValRat q 4 = 0)
    (v₆ : padicValRat q 6 = 0)
    (na : A ≠ 0) (nb : B ≠ 0) (nc : C ≠ 0)
    (ud : padicValRat q A ≠ padicValRat q B)
    (gt : padicValRat q A + 3*padicValRat q B < 2*padicValRat q C) :
    let P := 3*A^2 + 6*A*B + 4*C - B^2
    P ≠ 0 ∧ padicValRat q P = 2*min (padicValRat q A) (padicValRat q B) := by
  dsimp
  have h₁ : padicValRat q (3*A^2) = 2*padicValRat q A := by
    rw [padicValRat.mul (by norm_num) (pow_ne_zero _ na), v₃, padicValRat.pow]
    norm_num
  have h₂ : padicValRat q (6*A*B) = padicValRat q A + padicValRat q B := by
    rw [padicValRat.mul (mul_ne_zero (by norm_num) na) nb, padicValRat.mul (by norm_num) na, v₆]
    ring
  have h₃ : padicValRat q (4*C) = padicValRat q C := by
    rw [padicValRat.mul (by norm_num) nc, v₄, zero_add]
  have h₄ : padicValRat q (-(B^2)) = 2*padicValRat q B := by
    rw [padicValRat.neg, padicValRat.pow]
    norm_num
  have n₁ : 3*A^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ na)
  have n₂ : 6*A*B ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) na) nb
  have n₃ : 4*C ≠ 0 := mul_ne_zero (by norm_num) nc
  have n₄ : -(B^2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ nb)
  rcases lt_or_gt_of_ne ud with l|l
  · rw [min_eq_left l.le, ← h₁, sub_eq_add_neg]
    exact low4 n₁ n₂ n₃ n₄ (by omega) (by omega) (by omega)
  · rw [min_eq_right l.le, ← h₄,
      show 3*A^2+6*A*B+4*C-B^2= -(B^2)+3*A^2+6*A*B+4*C by ring]
    exact low4 n₄ n₁ n₂ n₃ (by omega) (by omega) (by omega)


theorem even_valuation {D : ℚ} (hd : D = 8*s^3+6*p*m)
    (hz : 2*a*b+D*c^2 = 2*s*(b^2+2*a*c))
    (hl : a^2+2*D*b*c-2*s*(2*a*b+D*c^2) = m)
    (v₃ : padicValRat q 3 = 0) (v₄ : padicValRat q 4 = 0)
    (v₆ : padicValRat q 6 = 0)
    (vm : 0 ≤ padicValRat q m)
    (vp : padicValRat q p = 0) (vs : padicValRat q s = 0)
    (nm : m ≠ 0) (np : p ≠ 0) (ns : s ≠ 0) :
    padicValRat q m % 2 = 0 := by
  by_cases nc : c = 0
  · subst c
    by_cases nb : b = 0
    · subst b
      have hm : m=a^2 := by linear_combination -hl
      rw [hm, padicValRat.pow]
      norm_num
    have ha : a=s*b := by
      apply mul_right_cancel₀ (show 2*b≠0 from mul_ne_zero (by norm_num) nb)
      linear_combination hz
    rw [ha] at hl
    have hm : m= -(3*(s*b)^2) := by linear_combination -hl
    rw [hm, padicValRat.neg,
      padicValRat.mul (by norm_num) (pow_ne_zero _ (mul_ne_zero ns nb)),
      v₃, padicValRat.pow]
    norm_num
  let t := b-2*s*c
  have eq := quartic hd hz hl (show t = b-2*s*c by rfl)
  have nt : t ≠ 0 := by
    intro e
    simp [e,nc,nm,np] at eq
  by_contra odd
  have ac : c^2*m*p ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ nc) nm) np
  have bc : s*t^2 ≠ 0 := mul_ne_zero ns (pow_ne_zero _ nt)
  have cc : c*m*p*t^3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero nc nm) np) (pow_ne_zero _ nt)
  have va : padicValRat q (c^2*m*p) = 2*padicValRat q c + padicValRat q m := by
    rw [padicValRat.mul (mul_ne_zero (pow_ne_zero _ nc) nm) np,
      padicValRat.mul (pow_ne_zero _ nc) nm, padicValRat.pow, vp]
    norm_num
  have vb : padicValRat q (s*t^2) = 2*padicValRat q t := by
    rw [padicValRat.mul ns (pow_ne_zero _ nt), padicValRat.pow, vs]
    norm_num
  have vc : padicValRat q (c*m*p*t^3) =
      padicValRat q c + padicValRat q m + 3*padicValRat q t := by
    rw [padicValRat.mul (mul_ne_zero (mul_ne_zero nc nm) np) (pow_ne_zero _ nt),
      padicValRat.mul (mul_ne_zero nc nm) np, padicValRat.mul nc nm,
      padicValRat.pow, vp]
    norm_num
  obtain ⟨nz, value⟩ := quarticValue v₃ v₄ v₆ ac bc cc (by omega) (by omega)
  have e := congrArg (padicValRat q) eq
  rw [padicValRat.mul nm (pow_ne_zero _ nt), padicValRat.pow,
      padicValRat.mul (by norm_num) nz, value, v₃] at e
  norm_num at e
  omega


theorem norm_square (D a b c s : ℚ) :
    let A := a^2 + 2*D*b*c
    let B := 2*a*b + D*c^2
    let C := b^2 + 2*a*c
    (D*C-2*s*A)^3 + D*(A-2*s*B)^3 + D^2*(B-2*s*C)^3 -
      3*D*(D*C-2*s*A)*(A-2*s*B)*(B-2*s*C) =
    (D-8*s^3)*(a^3+D*b^3+D^2*c^3-3*D*a*b*c)^2 := by
  dsimp
  ring

theorem point {D x : ℚ} (hd : D = 8*s^3+6*p*m)
    (hz : 2*a*b+D*c^2 = 2*s*(b^2+2*a*c))
    (hl : a^2+2*D*b*c-2*s*(2*a*b+D*c^2) = m)
    (hx : D*(b^2+2*a*c)-2*s*(a^2+2*D*b*c) = -2*m*x)
    (hm : m ≠ 0) :
    D-8*x^3 = 6*p*((a^3+D*b^3+D^2*c^3-3*D*a*b*c)/m)^2 := by
  have h := norm_square D a b c s
  dsimp at h
  rw [hx, hl, sub_eq_zero.mpr hz, show D-8*s^3=6*p*m by rw [hd]; ring] at h
  field_simp
  apply mul_left_cancel₀ hm
  linear_combination h

#print axioms norm_square
#print axioms point

#print axioms quartic
#print axioms even_valuation

end ThreeCubesResearch.GEKummer
