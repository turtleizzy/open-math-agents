import Dec27IDTraceSpan

namespace ThreeCubesResearch.IDTraceNorm

variable {x y a b h c t n : ℤ}

theorem output_bound (f : R t x y=n) (hn : ∀ k : ℤ, k^3≠3*n)
    (w : |n| ≤ |t|^3) (p : 0<q x y) (s : 3*x^2 ≤ q x y) :
    q x y ≤ 66*|t|^3 := by
  have eq : n=t^3+x^3+(2*t-x)*q x y := by rw [←f]; unfold R q P; ring
  have nz : 2*t-x ≠ 0 := by
    intro g
    have : x=2*t := by omega
    apply hn (3*t)
    rw [eq,g,this]
    ring
  have a : 1 ≤ |2*t-x| := by have := abs_pos.mpr nz;omega
  have l := (bounds (t:=t) (by rw [f]; exact w) p s).2
  have v := abs_add_le (t^3) (x^3)
  rw [abs_pow, abs_pow] at v
  have u := abs_add_le n (-(t^3+x^3))
  rw [show n+ -(t^3+x^3)=(2*t-x)*q x y by linear_combination eq,
      abs_mul,abs_of_pos p,abs_neg] at u
  have e := pow_le_pow_left₀ (abs_nonneg _) l 3
  have b := le_mul_of_one_le_left p.le a
  linarith

theorem input_bound (f : R (h*t) (c*x) (c*y)=h^3*n)
    (hh : 0<h) (hc : 0<c) (w : |n| ≤ |t|^3) (hp : 0<q x y) :
    27*h^2*|t|^2 ≤ c^2*q x y ∧ 3*c*|x*y*(x+y)| ≤ 8*h*|t| * q x y := by
  have hq : q (c*x) (c*y)=c^2*q x y := by unfold q;ring
  have hw : |R (h*t) (c*x) (c*y)| ≤ |h*t|^3 := by
    rw [f,abs_mul,abs_mul h t,abs_of_pos hh,abs_of_pos (by positivity : 0<h^3),mul_pow]
    exact mul_le_mul_of_nonneg_left w (by positivity)
  have p : 0<q (c*x) (c*y) := by rw [hq]; positivity
  have hs := span hw p
  have l := hs.1
  have b := hs.2.2
  rw [hq,abs_mul,abs_of_pos hh,mul_pow,←mul_assoc] at l
  rw [hq,show P (c*x) (c*y)=c^3*(x*y*(x+y)) by unfold P;ring,
      abs_mul,abs_of_pos (by positivity : 0<c^3),abs_mul h t,abs_of_pos hh] at b
  refine ⟨l,?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0<c^2)
  linear_combination b

#print axioms output_bound
#print axioms input_bound
end ThreeCubesResearch.IDTraceNorm
