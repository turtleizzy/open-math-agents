import Dec30NXTGap

/-! A conic identity and a divisibility bound for the two cross products. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {a b c d A B C D n u v i j U V : ℤ}

theorem Mixed.eqn (p : Mixed n a b c d) (e : v*d=u*c) :
    v^3*a*b+(-u)^3*c^2=0 := by
  apply mul_right_cancel₀ (p.row.nz p.dn).2.2
  linear_combination v^3*p.row.cube + congrArg (fun x : ℤ => x^3) e

theorem cross (x : Row n a b c d) (y : Row n A B C D)
    (h : V*a*b+U*c^2=0) (k : V*A*B+U*C^2=0) :
    V*n*(C-c)*(a*C*(A*c))=(a*C-A*c)*(V*(a*C*(A*c))+U*|c*C|^2) := by
  rw [sq_abs]
  linear_combination -V*C*(a*C*(A*c))*x.level + V*c*(a*C*(A*c))*y.level +
    A*c*C^2*h - a*C*c^2*k

theorem size (h : V*a*b+U*c^2=0) (k : V*A*B+U*C^2=0)
    (hu : 0<U) (z : i*(a*C)+j*(A*c)≠0) (r : 0 < |c*C|) :
    a*C*(A*c) ≤ U^2*(i*(a*C)+j*(A*c))^2*|c*C| := by
  have e : a*A ∣ U^2*(i*(a*C)+j*(A*c))^2 := by
    refine ⟨-U*V*i^2*a*B+2*U^2*i*j*c*C-U*V*j^2*A*b,?_⟩
    linear_combination U*i^2*a^2*k+U*j^2*A^2*h
  refine Int.le_of_dvd (by positivity) ?_
  rw [show a*C*(A*c)=a*A*(c*C) by ring]
  apply mul_dvd_mul e
  rcases le_total 0 (c*C) with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  exact dvd_neg.mpr (dvd_refl _)

#print axioms Mixed.eqn
#print axioms cross
#print axioms size

end Toric

end ThreeCubesResearch.NX
