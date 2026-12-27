import Dec27CyLift
import Dec27CyEven

/-! Varying the third factor permutes the errors modulo each power of the product of the first two norms. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

open Unscaled

variable {n S m q : ℤ} {A B C : Vec ℤ}

def vary (n : ℤ) (A B C : Vec ℤ) (r : ℤ) :=
  add C (mul n (base r 0) (adj n (mul n A B)))

theorem vary_prod (p : triple n A B C=base S 1) (r : ℤ) :
    triple n A B (vary n A B C r)=base (S+N n A*N n B*r) 1 := by
  have i (T : Vec ℤ) : triple n A B (add C T)=add (triple n A B C) (triple n A B T) := by
    apply Vec.ext <;> simp only [add,triple,mul] <;> ring
  rw [vary,i,p,triple,NormGrid.mul_comm,adj_cancel,NormGrid.norm_mul]
  apply Vec.ext <;> simp only [add,base,sc] <;> ring

def current (n S m : ℤ) (A B C : Vec ℤ) (t : ℤ) :=
  error n (S+N n A*N n B*(m*t)) A B (vary n A B C (m*t))

theorem current_eq (p : triple n A B C=base S 1) (hq : N n A*N n B=q)
    (nq : q≠0) (m t : ℤ) :
    current n S m A B C t = error n S A B C+
      m*t*(3*S^2+q*(3*S*m*t+q*m^2*t^2-6)) := by
  have e := prod_eq (vary_prod p (m*t))
  have g := prod_eq p
  rw [hq] at e g
  apply mul_left_cancel₀ nq
  unfold current error
  rw [hq]
  linear_combination e-g

theorem unit_current (p : triple n A B C=base S 1) (hq : N n A*N n B=q)
    (nq : q≠0) (cp : IsCoprime (3*m*n) q) :
    UnitStep q (3*m*S^2) (current n S m A B C) := by
  have cs : IsCoprime S q := by
    obtain ⟨a,b,hab⟩ := cp.of_mul_left_right
    have e := prod_eq p
    rw [hq] at e
    exact ⟨a*S^2,b-a*N n C,by linear_combination hab-a*e⟩
  refine ⟨cp.of_mul_left_left.mul_left cs.pow_left,?_⟩
  intro t u
  rw [current_eq p hq nq,current_eq p hq nq]
  exact ⟨m*(3*S*m*(t+u)+q*m^2*(t^2+t*u+u^2)-6),by ring⟩

#print axioms unit_current

end
end ThreeCubesResearch.CycleMatrix
