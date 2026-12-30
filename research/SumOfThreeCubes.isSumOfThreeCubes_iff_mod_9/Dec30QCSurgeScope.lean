import Dec30QCSurgeSplit

/-! The precision budget includes the cubic test powers and room for a large residual modulus. -/
namespace ThreeCubesResearch.QC

namespace Surge
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def span (b : ℕ) := (b^76000)^3
def full (b : ℕ) := Nat.lcmUpto (span b)

structure Scope (n : ℤ) (T : ℕ → Vec) (b h : ℕ) : Prop where
  big : 100000 ≤ b
  large : b ≤ h
  room : 100*h ≤ b^2
  log : (b^2)^700000 ≤ 2^h
  window : Patch.Window n T (b^2)
  flat : Patch.Flat T (b^2)
  no : ¬ IsSumOfThreeCubes n

theorem Scope.pos (e : Scope n T b h) : 0 < b := by have := e.big;omega
theorem Scope.size (e : Scope n T b h) : 100000 ≤ h := e.big.trans e.large
theorem Scope.row (e : Scope n T b h) : Row n T := e.window.row

set_option exponentiation.threshold 1500000 in
theorem Scope.test (e : Scope n T b h) (a : Patch.Wave T (b^2) q W) :
    (↑(full b):ℤ) ∣ dot W (T q)-dot W (T (full b)) := by
  have f := a.signal e.window
  have w : Pass T (span b) W (dot W (T q)) := by
    intro m p l
    apply f.match_all _ p
    apply l.trans
    unfold span
    rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right e.pos (by decide)
  exact w.extend e.row _ (Nat.lcmUpto_pos _) (dvd_refl _)

set_option exponentiation.threshold 1500000 in
theorem Scope.span_le (e : Scope n T b h) : span b ≤ 2^h := by
  apply le_trans _ e.log
  unfold span
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right e.pos (by decide)

theorem Scope.divisor (e : Scope n T b h) (m : q ∣ full b) (lo : 2^(60*h) < q) :
    ∃ d, d ∣ q ∧ 2^(59*h) ≤ d ∧ d ≤ 2^(60*h) := by
  have x := e.pos
  have y : 0 < span b := pow_pos (pow_pos x _) _
  obtain ⟨d,t,g⟩ := Patch.divisor (M:=q) (Q:=2^(60*h)) y (by decide : 0 < 1)
    (by decide : 0 < 1) (by simpa using (one_le_pow₀ (by decide : (1:ℕ) ≤ 2) (n:=60*h))) (by simpa using lo) m
  have a : 2^(60*h) ≤ d*span b := by simpa using g.hi
  refine ⟨d,t,?_,by simpa using g.lo⟩
  apply le_of_mul_le_mul_right _ (show (0:ℕ) < 2^h by positivity)
  rw [← pow_add,show 59*h+h=60*h by omega]
  exact a.trans (Nat.mul_le_mul_left _ e.span_le)

#print axioms Scope.test
#print axioms Scope.divisor
end
end Surge

end ThreeCubesResearch.QC
