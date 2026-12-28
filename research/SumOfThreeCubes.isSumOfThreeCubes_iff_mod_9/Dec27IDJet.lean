import Mathlib

/-! A rational map obtained by imposing contact order three at a conjugate pair. -/
namespace ThreeCubesResearch.IDJet

section
variable {R : Type*} [CommRing R]

def den (B J H T : R) : R := 16*(1-H)*B^2-8*B*T+3*T^2-8*(2*H+1)*J

def diff (B J H T n : R) : R :=
  32*B^2*T-4*B*(3*T^2-8*(2*H+1)*J)+3*T^3-8*(12*H^2+2*H-1)*n-32*B^3

def residual (B H n D Q : R) : R :=
  3*Q^2-D^3-48*B^2*H*D^2-48*B*H^2*(16*(B^3+n))*D-4*(4*H^3-1)*(16*(B^3+n))^2

set_option maxHeartbeats 2000000 in
theorem identity {B J H T n : R} (h : T*J=(4*H-1)*n) :
    n*residual B H n (den B J H T) (diff B J H T n) =
    8*(18*n^2*H-9*n^2-8*(B^3*n+J^3))*(T^3-8*(2*H+1)^3*n) := by
  unfold den diff residual
  linear_combination
    8*(24*B*n*(2*H+1)*(8*B*T+8*(2*H+1)*J-3*T^2)+27*(2*H+1)*T^3*n+8*(J*T)^2
      -(288*H^2+256*H+80)*J*T*n-(1152*H^3+736*H^2+64*H-80)*n^2)*h

end

variable {B J H T n D P y q : ℚ}

theorem square (hn : n≠0) (hd : D≠0)
    (hh : 18*n^2*H=9*n^2+8*(B^3*n+J^3)) (ht : T*J=(4*H-1)*n)
    (hD : D=den B J H T) (hp : P*D=16*(B^3+n))
    (hy : y= -B-H*P) (hq : 2*q*D=diff B J H T n) :
    P*(P^2+3*q^2)=4*(n-y^3) := by
  have he : residual B H n D (2*q*D)=0 := by
    apply mul_left_cancel₀ hn
    rw [hq,hD,identity ht,hh]
    ring
  unfold residual at he
  rw [← hp] at he
  subst y
  apply mul_left_cancel₀ (show (4:ℚ)*D^2≠0 by positivity)
  linear_combination P*he+D^2*hp

theorem exists_square (h : n*J*D*P≠0)
    (hh : 18*n^2*H=9*n^2+8*(B^3*n+J^3)) (ht : T*J=(4*H-1)*n)
    (hD : D=16*(1-H)*B^2-8*B*T+3*T^2-8*(2*H+1)*J)
    (hp : P*D=16*(B^3+n)) (hy : y= -B-H*P) :
    ∃ q : ℚ, P*(P^2+3*q^2)=4*(n-y^3) := by
  have hn : n≠0 := by intro e; simp [e] at h
  have hd : D≠0 := by intro e; simp [e] at h
  refine ⟨diff B J H T n/(2*D), square hn hd hh ht hD hp hy ?_⟩
  field_simp

#print axioms identity
#print axioms exists_square
end ThreeCubesResearch.IDJet
