import Dec30SCritSingleRoute

/-! Uniform polynomial loss in full multiplicative windows based at a single
active prime. The extra factors of q have no prime support restriction. -/
namespace ThreeCubesResearch.SCrit.Window
open Stride FX.Mesh DyadicCount RootBarrier SumOfThreeCubes Filter
open QC QC.Return QC.Band QC.Rim QC.Leap QC.Surge
variable {n K : ℤ} {T : ℕ → Vec} {S : Finset ℕ} {U V W X : Vec}
  {m p q a b c d h i j r s : ℕ}


theorem not_always (row : Row n T) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (f : Active T {p}) (j : ℕ) : ¬ Always T {p} j := by
  intro bad
  obtain ⟨d,b,h,r,W,l,e,b0⟩ := anchor row s no f bad
  obtain ⟨q,V,x⟩ := bad b l
  obtain ⟨m,U,y⟩ := bad (b^2) (l.trans (le_self_pow₀ e.ready.pos (by decide)))
  exact impossible e b0 x y

set_option exponentiation.threshold 1400100 in
/-- For arbitrarily large b there is no excessively short gradient direction
anywhere in the entire interval, provided the modulus has a large p-power divisor. -/
theorem uniform (row : Row n T) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (f : Active T {p}) (j : ℕ) :
    ∃ b, j ≤ b ∧ ∀ q, 2^(660*b) ≤ q → q ≤ 2^(670*b) →
      ∀ d, d ∣ q → Supported {p} d → 2^(650*b) ≤ d →
      ∀ v : Vec, v ≠ 0 → Seven.parallel q v (T q) → (q:ℤ)^2 < (b:ℤ)^1400000 * sz v^3 := by
  by_contra! bad
  apply not_always row s no f j
  intro b l
  obtain ⟨q,y,t,d,k,w,h,v,z,g,m⟩ := bad b l
  exact ⟨q,v,y,t,⟨d,k,w,h⟩,z,g,by rw [← pow_mul]; exact m⟩

#print axioms not_always
#print axioms uniform

end ThreeCubesResearch.SCrit.Window
