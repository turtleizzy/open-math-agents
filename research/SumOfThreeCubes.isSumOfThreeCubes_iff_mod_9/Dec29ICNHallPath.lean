import Dec26MAMovingSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two integral normalizations of the moving-sum family, with opposite signs. -/
namespace ThreeCubesResearch.ICN.Hall

def R {α : Type*} [CommRing α] (t : α) :=
  63 + 280*t^6 + 672*t^12 + 768*t^18 + 512*t^24

def S {α : Type*} [CommRing α] (t : α) :=
  3 + 20*t^6 + 32*t^12 + 32*t^18

theorem identity (t : ℤ) :
    (-36*t^4 - t*R t)^3 + (-36*t^4 + t*R t)^3 + (12*S t)^3 =
      18^3*(13*t^6+8) := by
  unfold R S
  ring

theorem divisible (t : ℤ) : (9:ℤ) ∣ R t ∧ (3:ℤ) ∣ S t := by
  constructor
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd (R t) 9).mp
    unfold R
    push_cast
    exact (show ∀ v : ZMod 9, R v = 0 by decide +kernel) _
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (S t) 3).mp
  unfold S
  push_cast
  exact (show ∀ v : ZMod 3, S v = 0 by decide +kernel) _

def arg (p : Bool) (j : ℤ) := if p then 6*j+1 else 3*j+2

def width (p : Bool) : ℤ := if p then 2 else 4

def T (p : Bool) (j : ℤ) := width p * arg p j

def level (p : Bool) (j : ℤ) :=
  if p then 832*(6*j+1)^6+8 else -(6656*(3*j+2)^6+1)

def A (p : Bool) (j : ℤ) := R (T p j) / 9

def B (p : Bool) (j : ℤ) := S (T p j) / 3

def X (p : Bool) (j : ℤ) :=
  if p then -2*(T p j)^4 - arg p j * A p j
  else (T p j)^4 + arg p j * A p j

def Y (p : Bool) (j : ℤ) :=
  if p then -2*(T p j)^4 + arg p j * A p j
  else (T p j)^4 - arg p j * A p j

def Z (p : Bool) (j : ℤ) := if p then 2*B p j else -B p j

theorem clear (p : Bool) (j : ℤ) :
    R (T p j) = 9*A p j ∧ S (T p j) = 3*B p j := by
  exact ⟨(Int.mul_ediv_cancel' (divisible _).1).symm, (Int.mul_ediv_cancel' (divisible _).2).symm⟩

theorem exact_level (p : Bool) (j : ℤ) :
    X p j ^ 3 + Y p j ^ 3 + Z p j ^ 3 = level p j := by
  have h := identity (T p j)
  rw [(clear p j).1, (clear p j).2] at h
  cases p <;> simp only [X, Y, Z, level, T, arg, width, Bool.false_eq_true,
    ↓reduceIte] at h ⊢
  · apply mul_left_cancel₀ (show (-36:ℤ)^3 ≠ 0 by decide)
    linear_combination h
  · apply mul_left_cancel₀ (show (18:ℤ)^3 ≠ 0 by decide)
    linear_combination h

theorem pair (p : Bool) (j : ℤ) :
    X p j + Y p j = (if p then -4 else 2) * T p j^4 := by
  cases p <;> simp [X, Y] <;> ring

theorem exact_bezout (p : Bool) (j : ℤ) :
    level p j + 13*arg p j^2*(X p j + Y p j) = if p then 8 else -1 := by
  rw [pair]
  cases p <;> simp [level, arg, T, width] <;> ring

private theorem oddX (j : ℤ) : ∃ t : ℤ, X true j = 2*t+1 := by
  have h := (clear true j).1
  unfold R T width at h
  simp only [↓reduceIte] at h
  have e : ∃ a : ℤ, A true j = 2*a+1 := by
    simp only [mul_pow] at h
    exact ⟨A true j / 2, by omega⟩
  obtain ⟨a,ha⟩ := e
  refine ⟨-T true j^4 - 6*j*a - 3*j - a - 1, ?_⟩
  simp only [X, ↓reduceIte, ha, arg]
  ring

theorem primitive (p : Bool) (j m : ℤ) (h1 : m ∣ X p j) (h2 : m ∣ Y p j)
    (h3 : m ∣ Z p j) : m ∣ 1 := by
  have h : m ∣ level p j := by
    rw [← exact_level]
    exact dvd_add (dvd_add (dvd_pow h1 (by decide : 3 ≠ 0)) (dvd_pow h2 (by decide)))
      (dvd_pow h3 (by decide))
  have t := dvd_add h (dvd_mul_of_dvd_right (dvd_add h1 h2) (13*arg p j^2))
  rw [exact_bezout] at t
  cases p
  · simpa using t
  · change m ∣ 8 at t
    obtain ⟨a,ha⟩ := oddX j
    rw [ha] at h1
    have u := dvd_sub (dvd_mul_of_dvd_left h1 (4*a^2-2*a+1)) (dvd_mul_of_dvd_left t (a^3))
    rwa [show (2*a+1)*(4*a^2-2*a+1)-8*a^3=1 by ring] at u

#print axioms identity
#print axioms divisible
#print axioms exact_level
#print axioms pair
#print axioms exact_bezout
#print axioms primitive
end ThreeCubesResearch.ICN.Hall
