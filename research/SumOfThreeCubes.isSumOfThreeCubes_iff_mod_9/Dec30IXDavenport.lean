import Mathlib

/-! A moving pair sum and an integer displacement at every level divisible by six. -/
namespace ThreeCubesResearch.IX.Davenport

set_option maxHeartbeats 800000

def P (u : ℤ) : ℤ := 2*u^4 + 12*u^3 + 42*u^2 + 70*u + 63
def Q (u : ℤ) : ℤ := u^3 + 4*u^2 + 10*u + 6

/-- The moving Davenport identity. -/
theorem davenport (u : ℤ) :
    u * P u ^ 2 - 4 * Q u ^ 3 = -27 * (4*u^2 + 13*u + 32) := by
  unfold P Q
  ring

/-- Select the constant term so that the prescribed target is correct modulo
the growing pair sum. -/
theorem choose (m b u : ℤ) (hu : u = 4*b^6 + 3*m) :
    u^3 - b^6*(4*u^2 + 13*u + 32) =
      4*(6*m) + u*((12*m - 13)*b^6 + 9*m^2 - 8) := by
  rw [hu]
  ring

theorem members (u : ℤ) (hu : u % 3 = 1) :
    ∃ p q : ℤ, 9*p = P u ∧ 3*q = Q u ∧ p % 2 = 1 := by
  obtain ⟨t, e⟩ : ∃ t : ℤ, u = 1 + 3*t := ⟨u / 3, by omega⟩
  refine ⟨18*t^4 + 60*t^3 + 90*t^2 + 66*t + 21, 9*t^3 + 21*t^2 + 21*t + 7,
    ?_, ?_, by omega⟩
  · rw [e]; unfold P; ring
  · rw [e]; unfold Q; ring

theorem residue (m b u : ℤ) (hu : u = 4*b^6 + 3*m)
    (hb : b % 3 = 1) (hm : b % 2 = m % 2) :
    u % 3 = 1 ∧ u % 2 = b % 2 ∧ 12 ∣ ((12*m - 13)*b^6 + 9*m^2 - 8) := by
  have h3 : b^6 % 3 = 1 := by
    have a : b ≡ 1 [ZMOD 3] := by unfold Int.ModEq; omega
    have h := a.pow 6
    unfold Int.ModEq at h
    norm_num at h
    exact h
  have h2 : b^3 % 2 = m % 2 := by
    rcases show b % 2 = 0 ∨ b % 2 = 1 by omega with f|f
    · have a : b ≡ 0 [ZMOD 2] := by unfold Int.ModEq; omega
      have h := a.pow 3
      unfold Int.ModEq at h
      norm_num at h
      omega
    · have a : b ≡ 1 [ZMOD 2] := by unfold Int.ModEq; omega
      have h := a.pow 3
      unfold Int.ModEq at h
      norm_num at h
      omega
  obtain ⟨t, ht⟩ : ∃ t : ℤ, b^3 = m + 2*t := ⟨(b^3-m)/2, by omega⟩
  have hf : b^6 = m^2 + 4*(m*t + t^2) := by
    calc
      b^6 = (b^3)^2 := by ring
      _ = _ := by rw [ht]; ring
  rw [sub_mul, mul_assoc 12 m]
  exact ⟨by omega, by omega, by omega⟩

structure Data (m b u x h j : ℤ) : Prop where
  sum : u = 4*b^6 + 3*m
  diff : 9*h = b^3 * P u
  third : 3*x = -b^2 * Q u
  shift : 12*j = (12*m - 13)*b^6 + 9*m^2 - 8
  parity : h % 2 = u % 2

theorem build (m b : ℤ) (hb : b % 3 = 1) (hm : b % 2 = m % 2) :
    ∃ u x h j : ℤ, Data m b u x h j := by
  let u := 4*b^6 + 3*m
  obtain ⟨hu, h2, j, hj⟩ := residue m b u rfl hb hm
  obtain ⟨p, q, hp, hq, ho⟩ := members u hu
  refine ⟨u, -b^2*q, b^3*p, j, rfl, ?_, ?_, hj.symm, ?_⟩
  · rw [← hp]; ring
  · rw [← hq]; ring
  · have a : b ≡ u [ZMOD 2] := by unfold Int.ModEq; omega
    have v : p ≡ 1 [ZMOD 2] := by unfold Int.ModEq; omega
    have h := (a.pow 3).mul v
    unfold Int.ModEq at h
    rw [mul_one] at h
    rw [h]
    rcases show u % 2 = 0 ∨ u % 2 = 1 by omega with f|f
    · have g : u ≡ 0 [ZMOD 2] := by unfold Int.ModEq; omega
      have l := g.pow 3
      unfold Int.ModEq at l
      rw [l, f]
      norm_num
    · have g : u ≡ 1 [ZMOD 2] := by unfold Int.ModEq; omega
      have l := g.pow 3
      unfold Int.ModEq at l
      rw [l, f]
      norm_num

theorem Data.row {m b u x h j : ℤ} (r : Data m b u x h j) :
    3*u*(h^2 - 4*j) = 4*(6*m - x^3) - u^3 := by
  have d : 81*h^2 = b^6 * P u ^ 2 := by
    calc
      81*h^2 = (9*h)^2 := by ring
      _ = _ := by rw [r.diff]; ring
  have f : 27*x^3 = -b^6 * Q u ^ 3 := by
    calc
      27*x^3 = (3*x)^3 := by ring
      _ = _ := by rw [r.third]; ring
  apply mul_left_cancel₀ (show (27 : ℤ) ≠ 0 by norm_num)
  linear_combination u * d + 4 * f + b^6 * davenport u +
    27 * choose m b u r.sum - 27*u * r.shift

theorem Data.output {m b u x h j : ℤ} (r : Data m b u x h j) :
    ∃ y z : ℤ, y+z = u ∧ y-z = h ∧ x^3+y^3+z^3 = 6*m+3*u*j ∧
      (h^2 - 4*j) % 4 = u^2 % 4 := by
  have e := r.parity
  let y := (u+h)/2
  let z := (u-h)/2
  have s : y+z = u := by unfold y z; omega
  have t : y-z = h := by unfold y z; omega
  have c := r.row
  rw [← s, ← t] at c
  refine ⟨y,z,s,t,?_,?_⟩
  · rw [← s]
    apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num)
    linear_combination c
  · have g : h^2 - 4*j = u^2 - 4*(y*z+j) := by rw [← s, ← t]; ring
    omega

#print axioms davenport
#print axioms choose
#print axioms members
#print axioms residue
#print axioms build
#print axioms Data.row
#print axioms Data.output

end ThreeCubesResearch.IX.Davenport
