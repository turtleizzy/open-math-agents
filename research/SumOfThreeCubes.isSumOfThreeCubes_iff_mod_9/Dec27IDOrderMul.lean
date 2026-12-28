import Dec27IDOrderReal

namespace ThreeCubesResearch.ID.Order

variable {R : Type*} [CommRing R]

def m0 (B a b c d e f : R) : R := a*d-B*(b*f+c*e)
def m1 (A B a b c d e f : R) : R := a*e+b*d-A*(b*f+c*e)-B*c*f
def m2 (A a b c d e f : R) : R := a*f+b*e+c*d-A*c*f

set_option maxHeartbeats 2000000 in
theorem mul_norm (A B a b c d e f : R) :
    norm A B (m0 B a b c d e f) (m1 A B a b c d e f) (m2 A a b c d e f) =
      norm A B a b c * norm A B d e f := by
  unfold norm m0 m1 m2
  ring

theorem mul_eval (A B t a b c d e f : R) (ht : t^3+A*t+B=0) :
    evalAt t (m0 B a b c d e f) (m1 A B a b c d e f) (m2 A a b c d e f) =
      evalAt t a b c * evalAt t d e f := by
  unfold evalAt m0 m1 m2
  linear_combination -(b*f+c*e+c*f*t)*ht

theorem power (A B a b c d e f : ℤ) (t : ℝ) (ht : t^3+A*t+B=0)
    (hu : norm A B d e f=1) (k : ℕ) :
    ∃ x y z : ℤ, norm A B x y z=norm A B a b c ∧
      evalAt t x y z=evalAt t a b c * evalAt t d e f ^ k := by
  induction k with
  | zero => exact ⟨a,b,c,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨x,y,z,h1,h2⟩ := ih
    refine ⟨m0 B x y z d e f,m1 A B x y z d e f,m2 A x y z d e f,?_,?_⟩
    · rw [mul_norm,hu,mul_one,h1]
    rw [pow_succ,←mul_assoc,←h2]
    unfold m0 m1 m2
    push_cast
    exact mul_eval (A:ℝ) B t x y z d e f ht

#print axioms mul_norm
#print axioms mul_eval
#print axioms power

end ThreeCubesResearch.ID.Order
