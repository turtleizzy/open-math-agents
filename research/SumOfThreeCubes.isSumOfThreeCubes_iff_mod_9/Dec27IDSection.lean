import Dec27IDTrace

/-! Rational sections of linear level with a quadratic common denominator. -/

namespace ThreeCubesResearch.ID.Trace

variable {n p l r d t x y z : ℚ}

/-- A chart with two free parameters at fixed level.
The second condition is linear in r when l ≠ 2p. -/
structure Row (p l r n d t x y z : ℚ) : Prop where
  hp : p ≠ 0
  level : n = 9*p^3-6*p*(r+l^2)+2*l^3+3*l*r
  den : d = r^2+l*n
  hd : d ≠ 0
  aux : d*t = n-l*r
  total : x+y+z = l+r*t
  sum : d*(x+y) = 3*p^2*n
  diff : 3*p*(x-y) = 2*r-n*t

namespace Row
variable (H : Row p l r n d t x y z)
include H

theorem total_aux : d*(x+y+z)=n*(r+l^2) := by
  rw [H.total]
  linear_combination l*H.den + r*H.aux

theorem lr_aux : r*(x+y+z)=n*(1-l*t) := by
  rw [H.total]
  linear_combination H.aux - t*H.den

theorem pair : 3*p*(x+z)=l*(x+y+z)+r-n*t ∧ 3*p*(y+z)=l*(x+y+z)-r := by
  have h : 3*p*(2*(x+y+z)-(x+y))=2*l*(x+y+z)-n*t := by
    apply mul_left_cancel₀ H.hd
    linear_combination (6*p-2*l)*H.total_aux - 3*p*H.sum + n*H.aux + n*H.level
  constructor
  · linear_combination (h + H.diff)/2
  · linear_combination (h - H.diff)/2

theorem product : (x+y)*(x+z) = p*((x+y+z)-n*t^2) := by
  have hc : n*(3*p*(x+z)) = d*((x+y+z)-n*t^2) := by
    rw [H.pair.1]
    linear_combination -(x+y+z)*H.den + n*t*H.aux - r*H.lr_aux
  apply mul_left_cancel₀ H.hd
  linear_combination (x+z)*H.sum + p*hc

theorem solves : x^3+y^3+z^3=n := by
  have hp : 3*p*(y+z)=l*(x+y+z)-r := H.pair.2
  let S := x+y+z
  have hl : l*(S-n*t^2)=S^2-n*t := by
    unfold S
    linear_combination -(x+y+z)*H.total - t*H.lr_aux
  have hr : r*(S-n*t^2)=n*(1-S*t) := by
    unfold S
    linear_combination n*t*H.total + H.lr_aux
  unfold S at hl hr
  linear_combination -3*(y+z)*H.product - ((x+y+z)-n*t^2)*hp - (x+y+z)*hl + hr

theorem norm :
    n^2*t^3-3*n*(x+y+z)*t+K n (x+y+z) (x+y) (x+z)=0 := by
  have hc : 3*p*(x+z)=l*(x+y+z)+r-n*t := H.pair.1
  have hl : l*((x+y+z)-n*t^2)=(x+y+z)^2-n*t := by
    linear_combination -(x+y+z)*H.total - t*H.lr_aux
  have hr : r*((x+y+z)-n*t^2)=n*(1-(x+y+z)*t) := by
    linear_combination n*t*H.total + H.lr_aux
  unfold K
  linear_combination -3*(x+z)*H.product - ((x+y+z)-n*t^2)*hc - (x+y+z)*hl - hr

omit H in
theorem integral {N X Y Z : ℤ} (h : Row p l r N d t X Y Z) :
    N % 9 = 0 ∨ N % 9 = 1 ∨ N % 9 = 8 := by
  exact rational (x:=X) (y:=Y) (z:=Z) (by exact_mod_cast h.solves) t h.norm

end Row

theorem explicit {q : ℚ}
    (hp : p ≠ 0) (hn : n=p^3+6*p*q^2+2*q^3+3*q*r)
    (hd : d=r^2+(2*p+q)*n) (hne : d ≠ 0)
    (ht : t=(n-(2*p+q)*r)/d)
    (hs : x+y=3*p^2*n/d)
    (hz : z=(r+p^2+4*p*q+q^2)*n/d)
    (hu : x-y=(2*r^3+(6*p+3*q)*n*r-n^2)/(3*p*d)) :
    Row p (2*p+q) r n d t x y z := by
  refine ⟨hp,?_,hd,hne,?_,?_,?_,?_⟩
  · linear_combination hn
  · rw [ht]
    field_simp
  · rw [hs,hz,ht]
    field_simp
    linear_combination -(2*p+q)*hd
  · rw [hs]
    field_simp
  · rw [hu,ht]
    field_simp
    linear_combination -2*r*hd

#print axioms Row.solves
#print axioms Row.norm
#print axioms Row.integral
#print axioms explicit
end ThreeCubesResearch.ID.Trace
