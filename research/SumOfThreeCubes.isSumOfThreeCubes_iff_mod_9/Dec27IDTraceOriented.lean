import Dec27IDTraceProjection

/-! A lower bound on the norm of a multiplier, uniform in the level. -/
namespace ThreeCubesResearch.IDTraceNorm

theorem combine {h c M T Q D : ℤ} (hh : 0<h) (hc : 0<c) (hm : 0<M) (ht : 0<T)
    (i : 27*h^2*T^2≤c^2*Q) (o : M*(c^2*Q) ≤ 66*T^3)
    (j : c*Q≤8*D*h^3*M^2*T) : h<c*D*M := by
  have g : 27*h^2*M ≤ 66*T := by
    apply le_of_mul_le_mul_right _ (by positivity : 0<T^2)
    linear_combination M*i+o
  have k : 27*T ≤ 8*c*D*h*M^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0<h^2*T)
    linear_combination i+c*j
  have a : 729*h ≤ 528*c*D*M := by
    apply le_of_mul_le_mul_right _ (by positivity : 0<h*M)
    linear_combination 27*g+66*k
  linarith

variable {x y a b h c t n : ℤ}

theorem aligned.oriented (e : aligned h c t a b x y)
    (hh : 4≤h) (hc : 0<c) (hm : 0 < m a b) (hr : 0<q x y)
    (p : IsCoprime x y) (f : R t (c*A a b x y) (c*B a b x y)=n)
    (ht : |n| ≤ |t|^3) (hn : ∀ k : ℤ, k^3≠3*n)
    (s : 3*(A a b x y)^2 ≤ m a b*q x y) :
    h < c*(Int.gcd (q x y) c : ℤ)*m a b := by
  have hp : 0<h := by omega
  have ht' : 0 < |t| := by
    by_contra! he
    have ht₀ : |t|=0 := le_antisymm he (abs_nonneg _)
    rw [ht₀] at ht
    exact hn 0 (by simp at ht; simp [ht])
  have q' : q (c*A a b x y) (c*B a b x y)=m a b*(c^2*q x y) := by
    rw [show q (c*A a b x y) (c*B a b x y) = c^2*q (A a b x y) (B a b x y)
         by unfold q;ring,norm]
    ring
  have pos : 0<q (c*A a b x y) (c*B a b x y) := by rw [q']; positivity
  have s' : 3*(c*A a b x y)^2 ≤ q (c*A a b x y) (c*B a b x y) := by
    rw [q']
    linear_combination c^2*s
  have g := output_bound f hn ht pos s'
  rw [q'] at g
  have j := bounds (t:=t) (by rw [f];exact ht) pos s'
  rw [abs_mul,abs_of_pos hc] at j
  have fi : R (h*t) (c*x) (c*y)=h^3*n := by
    have v := e.transfer
    rw [mul_add c x y,←sub_sub,mul_add c (A a b x y) _,←sub_sub,center,center,f] at v
    linarith
  have b₁ := input_bound fi hp hc ht hr
  have w := modulus e p hh hc ht' hm hr j.1 j.2 b₁.2
  exact combine hp hc hm ht' b₁.1 g w

#print axioms aligned.oriented
end ThreeCubesResearch.IDTraceNorm
