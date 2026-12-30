import Dec30LFTaylor

/-! Integer inequalities for passing between the size of a lift and the size of its correction. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

omit [NeZero q] in
theorem cube_plus (h : 0 ≤ x) (k : 0 ≤ y) :
    (x+y)^3 ≤ 8*(x^3+y^3) := by
  rcases le_total x y with l|l
  · apply (pow_le_pow_left₀ (by omega : 0 ≤ x+y) (show x+y ≤ 2*y by omega) 3).trans
    rw [mul_pow]
    linarith only [pow_nonneg h 3]
  apply (pow_le_pow_left₀ (by omega : 0 ≤ x+y) (show x+y ≤ 2*x by omega) 3).trans
  rw [mul_pow]
  linarith only [pow_nonneg k 3]

theorem correction_small (h : sz (X+(q:ℤ) • W)^3 ≤ M*(q:ℤ)^4)
    (l : sz X ≤ (q:ℤ)) : sz W^3 ≤ 8*(M+1)*(q:ℤ) := by
  have p : 0 < (q:ℤ) := by exact_mod_cast NeZero.pos q
  have a := sub_sz (X+(q:ℤ) • W) X
  rw [add_sub_cancel_left,sc_sz,abs_of_pos p] at a
  have w := sz_nonneg W
  apply le_of_mul_le_mul_left _ (pow_pos p 3)
  rw [←mul_pow]
  apply (pow_le_pow_left₀ (by positivity) a 3).trans
  apply (cube_plus (sz_nonneg _) (sz_nonneg _)).trans
  have v := pow_le_pow_left₀ (sz_nonneg _) l 3
  have e : (q:ℤ)^3 ≤ (q:ℤ)^4 := pow_le_pow_right₀ (by omega) (by decide)
  linarith only [h,v,e]

theorem corrected_size (l : sz X ≤ (q:ℤ)) (b : sz W^3 ≤ C*(q:ℤ)) :
    sz (X+(q:ℤ) • W)^3 ≤ 8*(C+1)*(q:ℤ)^4 := by
  have p : 0 < (q:ℤ) := by exact_mod_cast NeZero.pos q
  have u := add_sz X ((q:ℤ) • W)
  apply (pow_le_pow_left₀ (sz_nonneg _) u 3).trans
  apply (cube_plus (sz_nonneg _) (sz_nonneg _)).trans
  rw [sc_sz,abs_of_pos p,mul_pow]
  have v := pow_le_pow_left₀ (sz_nonneg _) l 3
  have e : (q:ℤ)^3 ≤ (q:ℤ)^4 := pow_le_pow_right₀ (by omega) (by decide)
  linarith only [v,e,mul_le_mul_of_nonneg_left b (pow_nonneg p.le 3)]

#print axioms correction_small
#print axioms corrected_size

end
end ThreeCubesResearch.LF
