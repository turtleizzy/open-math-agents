import Dec28SampleHeight
import Mathlib.Data.Int.ModEq

/-! An interpolation inequality for any triple of congruence-preserving integer functions. -/
namespace ThreeCubesResearch.SampleHeight

open Matrix Finset
def values (r : W) (f : ℤ → T) : Forms := Matrix.of fun i => f (r i)

def Compatible (f : ℤ → T) :=
  ∀ {m a b : ℤ}, a ≡ b [ZMOD m] → ∀ j, f a j ≡ f b j [ZMOD m]

variable {r : W} {f : ℤ → T} {q : T} {t N H : ℤ}

theorem Compatible.cut (c : Compatible f) (z : f t ⬝ᵥ q=0) (r : W) :
    ∃ h : W, Cut r (values r f) t q h := by
  have v (i : I) : r i-t ∣ (values r f *ᵥ q) i := by
    have e : t ≡ r i [ZMOD r i-t] := Int.modEq_iff_dvd.mpr dvd_rfl
    rw [← sub_zero ((values r f *ᵥ q) i),← z]
    change _ ∣ (∑ j, f (r i) j*q j) - ∑ j, f t j*q j
    rw [← sum_sub_distrib]
    exact dvd_sum fun j _ => Int.modEq_iff_dvd.mp ((c e j).mul_right (q j))
  choose h he using v
  exact ⟨h,he⟩

theorem Compatible.height (c : Compatible f) (b : Bound r (values r f) N)
    (d : (sample r (values r f)).det≠0)
    (nq : q≠0) (z : f t ⬝ᵥ q=0) (u : ∀ j, |q j|≤H) (l : 2*N≤|t|) :
    |t|^3≤54*N^4*H := by
  obtain ⟨h,e⟩ := c.cut z r
  exact e.height b u l d nq

#print axioms Compatible.height

end ThreeCubesResearch.SampleHeight
