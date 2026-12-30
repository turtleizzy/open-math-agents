import Dec30NXAGapForm

/-! An explicit rational family with unbounded powers of two in its reduced denominators. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne DGap

set_option maxHeartbeats 2000000

namespace AGap

def X₂ (a q : ℤ) := a^4-8*q*a
def Y₂ (a q : ℤ) := a^6+20*q*a^3-8*q^2

theorem duplication (a q : ℤ) :
    X₂ a q ^3+64*q*(a^3+q)^3=Y₂ a q ^2 := by
  unfold X₂ Y₂
  ring

structure Point (p a b l : ℤ) : Prop where
  eq : a^3-432*p^2*l^6=b^2
  unit : ¬2∣a
  den : l≠0

variable {p a b l r t : ℤ}

theorem initial (e : p=r*U r t) (o : ¬2∣p) : Point p (3*U r t) (9*t*U r t) 1 := by
  refine ⟨?_,?_,by decide⟩
  · rw [e]
    unfold U
    ring
  intro d
  exact o (by rw [e]; exact dvd_mul_of_dvd_right ((Int.prime_two.dvd_or_dvd d).resolve_left
    (by decide)) _)

theorem Point.step (s : Point p a b l) :
    Point p (X₂ a (-432*p^2*l^6)) (Y₂ a (-432*p^2*l^6)) (2*b*l) := by
  have u : b≠0 := by
    intro h
    apply s.unit
    apply Int.prime_two.dvd_of_dvd_pow (n:=3)
    have v := s.eq
    rw [h] at v
    exact ⟨216*p^2*l^6,by linear_combination v⟩
  refine ⟨?_,?_,mul_ne_zero (mul_ne_zero (by decide) u) s.den⟩
  · have q : a^3+(-432*p^2*l^6)=b^2 := by linear_combination s.eq
    have j := duplication a (-432*p^2*l^6)
    rw [q] at j
    linear_combination j
  intro d
  apply s.unit
  apply Int.prime_two.dvd_of_dvd_pow (n:=4)
  unfold X₂ at d
  exact (dvd_sub_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : (2:ℤ)∣8) _) _)).mp d

theorem Point.raise (s : Point p a b l) (j : ℕ) :
    ∃ x y z : ℤ, Point p x y z ∧ 2^j∣z := by
  induction j with
  | zero => exact ⟨_,_,_,s,by simp⟩
  | succ j ih =>
    obtain ⟨x,y,z,w,d⟩ := ih
    refine ⟨_,_,_,w.step,?_⟩
    rw [pow_succ',mul_assoc]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right d _)

#print axioms Point.raise

end AGap

end ThreeCubesResearch.NX
