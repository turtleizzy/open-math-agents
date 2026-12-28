import Dec28CycloBase

/-! Reduction at the large quadratic factor yields a linear congruence. -/
namespace ThreeCubesResearch.CycloGap

def k (P D G : ℤ) := 6*G*P^4*D
def alpha (P D A l : ℤ) := 36*P^4*D^2*A^2*l
def beta (P D G i : ℤ) := -8*i*G^2*D*P^3
def gamma (P D G i n : ℤ) := -4*i*G^2*D^2*P^2-12*n*P*D^5

variable {P D A G i n l N p r W x K t : ℤ}

set_option maxHeartbeats 1000000 in
theorem Row.linear_cong (s : Seed P D A G n l)
    (h : Row P D A G i n l N p r W x K t) (e : E P D p W≠0) :
    ∃ z : ℤ, k P D G*t=alpha P D A l+beta P D G i*r+gamma P D G i n*r*p+z*W := by
  let V := 2*D*(18*A^2*D^2*P*l*p-18*A^2*D*P^2*l+
      2*i*D^2*G*p^2*t-2*i*D*G^2*p*r-3*D*G*P*p*t+4*i*G^2*P*r+3*G*P^2*t)
  let U := D^3*p*(P-D*p)*(36*A*D^2*P*l^2*p-12*D^3*P*W*l^3*p+
      12*D^2*P^2*W*l^3+p*t^2)
  refine ⟨r*V+U,?_⟩
  have u := h.cancel s e
  have v := h.quad
  unfold residual R E L at u
  unfold F at v
  unfold k alpha beta gamma V U
  linear_combination -D^3*p*u-V*v

#print axioms Row.linear_cong

end ThreeCubesResearch.CycloGap
