import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Ring.Divisibility.Basic

/-! Multiplication, norm and adjugate in the cubic order with t³=n.
No hypothesis on the index of the order or the bad primes is needed. -/

namespace ThreeCubesResearch.NormGrid

@[ext] structure Vec (R : Type*) where
  r : R
  s : R
  t : R

section
variable {R : Type*} [CommRing R]

def mul (n : R) (P Q : Vec R) : Vec R :=
  ⟨P.r*Q.r + n*(P.s*Q.t + P.t*Q.s), P.r*Q.s+P.s*Q.r+n*P.t*Q.t,
    P.r*Q.t + P.s*Q.s + P.t*Q.r⟩

def sc (k : R) (P : Vec R) : Vec R := ⟨k*P.r,k*P.s,k*P.t⟩

def adj (n : R) (P : Vec R) : Vec R :=
  ⟨P.r^2-n*P.s*P.t,n*P.t^2-P.r*P.s,P.s^2-P.r*P.t⟩

def N (n : R) (P : Vec R) : R :=
  P.r^3+n*P.s^3+n^2*P.t^3-3*n*P.r*P.s*P.t

def ev (z : R) (P : Vec R) : R := P.r + P.s*z + P.t*z^2

def thetaSub (z : R) : Vec R := ⟨-z,1,0⟩

theorem mul_comm (n : R) (P Q : Vec R) : mul n P Q = mul n Q P := by
  apply Vec.ext <;> simp only [mul] <;> ring

theorem mul_sc (n k : R) (P Q : Vec R) :
    mul n (sc k P) Q = sc k (mul n P Q) := by
  apply Vec.ext <;> simp only [mul,sc] <;> ring

theorem norm_mul (n : R) (P Q : Vec R) :
    N n (mul n P Q) = N n P * N n Q := by
  simp only [N,mul]
  ring

theorem norm_sc (n k : R) (P : Vec R) : N n (sc k P) = k^3 * N n P := by
  simp only [N,sc]
  ring

theorem norm_theta (n z : R) : N n (thetaSub z) = n-z^3 := by
  simp only [N,thetaSub]
  ring

theorem adj_twice (n : R) (P : Vec R) :
    adj n (adj n P) = sc (N n P) P := by
  apply Vec.ext <;> simp only [adj,N,sc] <;> ring

theorem adj_cancel (n : R) (P Q : Vec R) :
    mul n (mul n Q (adj n P)) P = sc (N n P) Q := by
  apply Vec.ext <;> simp only [mul,adj,N,sc] <;> ring

theorem eval_mul (n z : R) (P Q : Vec R) :
    ev z (mul n P Q) =
    ev z P * ev z Q + (n-z^3)*(P.s*Q.t+P.t*Q.s+z*P.t*Q.t) := by
  simp only [ev,mul]
  ring

theorem divides_norm {m n z : R} {P : Vec R}
    (hz : m ∣ n-z^3) (hp : m ∣ ev z P) : m ∣ N n P := by
  rw [show N n P = ev z P * (P.r^2+z^2*P.s^2+z^4*P.t^2-z*P.r*P.s-
        z^2*P.r*P.t-z^3*P.s*P.t) +
      (n-z^3)*(P.s^3+(n+z^3)*P.t^3-3*P.r*P.s*P.t) by unfold ev N; ring]
  exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_left hz _)

/-- Dividing the product by m works even at common prime factors of the
two conjugate factors of the norm. -/
theorem divides_adjoint {m n z : R} {P : Vec R}
    (hz : m ∣ n-z^3) (hp : m ∣ ev z P) :
    ∃ A, mul n (thetaSub z) (adj n P) = sc m A := by
  obtain ⟨k,hk⟩ := hz
  obtain ⟨l,hl⟩ := hp
  refine ⟨⟨z*(z*P.s-P.r)*l+(P.s^2-P.r*P.t+z*P.s*P.t)*k,
    (P.r-z^2*P.t)*l-(P.s*P.t+z*P.t^2)*k,(z*P.t-P.s)*l+P.t^2*k⟩,?_⟩
  unfold ev at hl
  apply Vec.ext <;> simp only [mul,thetaSub,adj,sc]
  · linear_combination z*(z*P.s-P.r)*hl+(P.s^2-P.r*P.t+z*P.s*P.t)*hk
  · linear_combination (P.r-z^2*P.t)*hl-(P.s*P.t+z*P.t^2)*hk
  · linear_combination (z*P.t-P.s)*hl+P.t^2*hk

end

theorem sc_inj {m : ℤ} (hm : m ≠ 0) {P Q : Vec ℤ} (he : sc m P = sc m Q) :
    P = Q := by
  exact Vec.ext (mul_left_cancel₀ hm (congrArg Vec.r he))
    (mul_left_cancel₀ hm (congrArg Vec.s he)) (mul_left_cancel₀ hm (congrArg Vec.t he))

#print axioms norm_mul
#print axioms divides_adjoint
end ThreeCubesResearch.NormGrid
