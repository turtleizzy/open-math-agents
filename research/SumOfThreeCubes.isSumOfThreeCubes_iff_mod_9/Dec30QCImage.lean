import Dec30QCCusp
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Lemmas

/-! A rational mark with integral coordinates gives three cleared integer
identities. The coordinates may first be enlarged by an auxiliary integer c. -/
namespace ThreeCubesResearch.QC

open AGI.Quintic

def Image (a b r s c m i j l : ℤ) : Prop :=
  let y := (a:ℚ)/b
  let t := 3*(m:ℚ)*((r:ℚ)/s)^3
  let scale := (c:ℚ)*s/r
  Q y t ≠ 0 ∧
    i = scale * X y t / Q y t ∧
    j = scale * Y y t / Q y t ∧
    l = scale * Z y t / Q y t

private theorem relations (a b r s c n i j l : ℚ)
    (hr : r ≠ 0) (hq : Q a n ≠ 0)
    (hi : i = c*s/r * X a n / Q a n)
    (hj : j = c*s/r * Y a n / Q a n)
    (hl : l = c*s/r * Z a n / Q a n) :
    i^3+j^3+l^3 = (c*s/r)^3*n ∧
    2*c*pNum (a*b) b (n*s^3) s =
      (i-j)*qNum (a*b) b r (n*s^3) s ∧
    (i+j)*qNum (a*b) b r (n*s^3) s =
      72*c*hNum (a*b) b^3*(n*s^3)*(s^3-n*s^3)*s^9 := by
  rw [hi,hj,hl,p_clear,q_clear,h_clear]
  have hm : X a n - Y a n = 2*pack P (a^3) n := by unfold X Y;ring
  constructor
  · rw [div_pow,div_pow,div_pow,← add_div,← add_div,mul_pow,mul_pow,mul_pow,
      ← mul_add,← mul_add,family]
    field_simp
  constructor
  · rw [← sub_div,← mul_sub,hm]
    field_simp
  · rw [← add_div,← mul_add,pair]
    field_simp

theorem image_eq {a b r s c m i j l : ℤ}
    (hb : b≠0) (hr : r≠0) (hs : s≠0) (h : Image a b r s c m i j l) :
    i^3+j^3+l^3 = 3*m*c^3 ∧
    2*c*pNum a b (3*m*r^3) s = (i-j)*qNum a b r (3*m*r^3) s ∧
    (i+j)*qNum a b r (3*m*r^3) s = 72*c*hNum a b^3*(3*m*r^3)*(s^3-3*m*r^3)*s^9 := by
  have hb' : (b:ℚ)≠0 := by exact_mod_cast hb
  have hr' : (r:ℚ)≠0 := by exact_mod_cast hr
  have hs' : (s:ℚ)≠0 := by exact_mod_cast hs
  obtain ⟨hq,hi,hj,hl⟩ := h
  have H := relations ((a:ℚ)/b) b r s c (3*(m:ℚ)*((r:ℚ)/s)^3) i j l
    hr' hq hi hj hl
  rw [div_mul_cancel₀ _ hb', div_pow (r:ℚ) s 3,
    mul_assoc _ ((r:ℚ)^3/s^3) (s^3),div_mul_cancel₀ _ (pow_ne_zero 3 hs')] at H
  obtain ⟨h₁,h₂,h₃⟩ := H
  refine ⟨?_,?_,?_⟩
  · have eq : (i:ℚ)^3 + j^3 + l^3 = 3*(m:ℚ)*c^3 := by rw [h₁]; field_simp
    exact_mod_cast eq
  · apply Int.cast_injective (α:=ℚ)
    simp only [Int.cast_mul,cast_p,cast_q]
    push_cast
    exact h₂
  · apply Int.cast_injective (α:=ℚ)
    simp only [Int.cast_mul,Int.cast_pow,cast_h,cast_q]
    push_cast
    exact h₃

#print axioms image_eq

end ThreeCubesResearch.QC
