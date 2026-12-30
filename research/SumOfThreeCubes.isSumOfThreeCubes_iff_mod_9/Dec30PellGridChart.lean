import Dec30PellGridDecode

/-! The two conjugate coordinates of a Pell orbit, in any residue field containing the roots. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

namespace Seed
variable (s : Seed n P)

variable {F : Type*} [Field F]

def value (r : F) (z : ℤ × ℤ) := (z.1:F)+r*z.2
def lambda (r : F) := (s.U:F)+r*s.V

theorem spin (r : F) (hr : r^2=(discr s.u s.v:F)) (k : ℕ) :
    value r (s.walk k)=(s.lambda r)^k * value r (s.walk 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,← ih]
    simp only [walk,value,lambda]
    push_cast
    linear_combination -(s.V:F)*(s.walk k).2*hr

theorem inverse (r : F) (hr : r^2=(discr s.u s.v:F)) :
    s.lambda r*s.lambda (-r)=1 := by
  have e : (s.U:F)^2-(discr s.u s.v:F)*s.V^2=1 := by
    simpa using congrArg (fun z : ℤ => (z:F)) s.norm
  unfold lambda
  linear_combination e - (s.V:F)^2*hr

theorem periodic (r : F) (hr : r^2=(discr s.u s.v:F)) (hr' : (2:F)*r≠0)
    {m k t : ℕ} (per : s.lambda r ^ m=1) (add : m ∣ t) :
    ((s.walk (k+t)).1:F)=(s.walk k).1 ∧ ((s.walk (k+t)).2:F)=(s.walk k).2 := by
  have neg : s.lambda (-r)^m=1 := by
    have e := congrArg (fun z : F => z^m) (s.inverse _ hr)
    simpa [mul_pow,per] using e
  obtain ⟨j,rfl⟩ := add
  have eq (w : F) (hw : w^2=(discr s.u s.v:F)) (p : s.lambda w^m=1) :
      value w (s.walk (k+m*j))=value w (s.walk k) := by
    rw [s.spin _ hw,s.spin _ hw k,pow_add,pow_mul,p,one_pow,mul_one]
  have e := eq r hr per
  have f := eq (-r) (by simpa using hr) neg
  unfold value at e f
  have b : ((s.walk (k+m*j)).2:F)=(s.walk k).2 := by
    apply mul_left_cancel₀ hr'
    linear_combination e-f
  exact ⟨by rw [b] at e;exact add_right_cancel e,b⟩

#print axioms spin
#print axioms periodic

end Seed

end ThreeCubesResearch.PellGrid
