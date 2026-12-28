import Dec27IDTraceOriented

/-! The multiplier bound without choosing a particular ordering of the output. -/
namespace ThreeCubesResearch.IDTraceNorm

variable {x y a b h c t n : ℤ}

theorem rotA (a b x y : ℤ) : A (-b) (a-b) x y=B a b x y := by
  unfold A B;ring
theorem rotB (a b x y : ℤ) : B (-b) (a-b) x y= -(A a b x y+B a b x y) := by
  unfold A B; ring
theorem rotM (a b : ℤ) : m (-b) (a-b)=m a b := by unfold m;ring

theorem aligned.rotate (e : aligned h c t a b x y) :
    aligned h c t (-b) (a-b) x y := by
  unfold aligned at *
  rw [rotA,rotB,rotM]
  linear_combination e

theorem rotR (h₀ : R t (c*A a b x y) (c*B a b x y)=n) :
    R t (c*A (-b) (a-b) x y) (c*B (-b) (a-b) x y)=n := by
  rw [rotA,rotB,←h₀]
  unfold R P q
  ring

theorem aligned.bound (e : aligned h c t a b x y)
    (hh : 4≤h) (hc : 0<c) (hm : 0 < m a b) (hr : 0<q x y)
    (p : IsCoprime x y) (f : R t (c*A a b x y) (c*B a b x y)=n)
    (ht : |n| ≤ |t|^3) (hn : ∀ k : ℤ, k^3≠3*n) :
    h < c*(Int.gcd (q x y) c : ℤ)*m a b := by
  have s := angular_min (A a b x y) (B a b x y)
  rw [norm] at s
  rcases s with s|s|s
  · exact e.oriented hh hc hm hr p f ht hn s
  · rw [←rotM]
    apply e.rotate.oriented hh hc (by rwa [rotM]) hr p (rotR f) ht hn
    rwa [rotM,rotA]
  · rw [←rotM,←rotM]
    apply e.rotate.rotate.oriented hh hc (by rwa [rotM,rotM]) hr p (rotR (rotR f)) ht hn
    rwa [rotA,rotB,rotM,rotM,neg_sq]

#print axioms aligned.bound
end ThreeCubesResearch.IDTraceNorm
