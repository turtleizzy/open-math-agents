import Dec27CRLift

/-! Coherent square roots at the two factors of a cubic difference. -/
namespace ThreeCubesResearch.CycloGap

def F (P D p : ℤ) := P^2+P*D*p+D^2*p^2
def L (P D p : ℤ) := P-D*p
def R (P D G i p : ℤ) := G*(2*i*P^2+(2*i-3)*P*D*p+2*i*D^2*p^2)
def E (P D p W : ℤ) := L P D p*W

variable {P D A B C G i n l N p r W x K t : ℤ}

theorem source (h : A^3+B^3+C^3=n*D^3) :
    4*A^3+(B+C)^3+3*(B+C)*(B-C)^2=4*n*D^3 := by linear_combination 4*h

theorem mul_F (h : r*W=F P D p) : r*E P D p W=P^3-D^3*p^3 := by
  unfold E L
  unfold F at h
  linear_combination (P-D*p)*h

theorem R_square (h : r*W=F P D p) (G : ℤ) (hi : i=0 ∨ i=1) :
    R P D G i p^2=9*G^2*P^2*D^2*p^2+4*i*G^2*L P D p*r*E P D p W := by
  unfold R L
  rcases hi with rfl|rfl
  · ring
  linear_combination -4*G^2*(P-D*p)*mul_F h

structure Seed (P D A G n l : ℤ) : Prop where
  P0 : P≠0
  D0 : D≠0
  G0 : G≠0
  l0 : l≠0
  eq : 4*A^3+P^3+3*P*G^2=4*n*D^3

structure Row (P D A G i n l N p r W x K t : ℤ) : Prop where
  flag : i=0 ∨ i=1
  quad : r*W=F P D p
  back : p ∣ r^3-N
  linear : P*x=A*p+l*E P D p W
  height : 3*p*K=4*n-4*x^3-p^3
  root : (E P D p W*t+R P D G i p)^2=9*P^4*D^2*K

def residual (P D A G i n l p r W t : ℤ) :=
  p*(E P D p W*t^2+2*R P D G i p*t+4*i*G^2*L P D p*r)+
   36*P*D^2*A^2*l*p^2+36*P*D^2*A*l^2*p*E P D p W+
   12*P*D^2*l^3*E P D p W^2-12*n*P*D^2*r

set_option maxHeartbeats 1200000 in
theorem Row.cancel (s : Seed P D A G n l)
    (h : Row P D A G i n l N p r W x K t) (e : E P D p W≠0) :
    residual P D A G i n l p r W t=0 := by
  apply mul_left_cancel₀ e
  unfold residual
  have u : (P*x)^3=(A*p+l*E P D p W)^3 := congrArg (· ^ 3) h.linear
  linear_combination p*h.root-p*R_square h.quad G h.flag+3*P^4*D^2*h.height-
    12*P*D^2*u-3*P*D^2*p^3*s.eq-12*n*P*D^2*mul_F h.quad

#print axioms Row.cancel

end ThreeCubesResearch.CycloGap
