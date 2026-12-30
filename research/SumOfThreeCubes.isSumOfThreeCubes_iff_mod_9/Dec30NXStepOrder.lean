import Dec30NXSyncIff

/-! A multiplicity congruence for sparse auxiliary polynomials in positive characteristic. -/

namespace ThreeCubesResearch.NX
open Polynomial Finset Function

set_option maxHeartbeats 2000000

namespace Step

variable {F : Type*} [Field F] {p a k : ℕ} [CharP F p] {f : F[X]}

theorem nonzero_derivative (h : f≠0) (t : F) (i : ¬p∣rootMultiplicity t f) :
    derivative f≠0 ∧ rootMultiplicity t (derivative f) + 1=rootMultiplicity t f := by
  have j : 0 < rootMultiplicity t f := Nat.pos_of_ne_zero (by rintro q;exact i (by rw [q];simp))
  have v := (rootMultiplicity_pos h).mp j
  have e := derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors v
    (mem_nonZeroDivisors_of_ne_zero (mt (CharP.cast_eq_zero_iff F p _).mp i))
  constructor
  · intro b
    rw [b,rootMultiplicity_zero] at e
    have l : 1 < rootMultiplicity t f := by
      apply lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors h
      · intro m g
        interval_cases m
        · exact v
        simpa [b,IsRoot]
      simp
    omega
  omega

theorem sparse (h : f≠0) (d : derivative^[a] f=0) (t : F) (p : ℕ) [CharP F p] :
    ∃ u v : ℕ, rootMultiplicity t f=p*u+v ∧ v<a := by
  induction a generalizing f with
  | zero => exact (h d).elim
  | succ a ih =>
    by_cases b : p∣rootMultiplicity t f
    · obtain ⟨u,e⟩ := b
      exact ⟨u,0,by simpa using e,Nat.succ_pos _⟩
    obtain ⟨n,r⟩ := nonzero_derivative h t b
    obtain ⟨u,v,e,l⟩ := ih n (by simpa only [iterate_succ_apply] using d)
    exact ⟨u,v+1,by omega,by omega⟩

theorem times_power {g : F[X]} (h : f≠0) (i : g≠0) (t : F) (k : ℕ) :
    rootMultiplicity t (g*f^k) = rootMultiplicity t g + k*rootMultiplicity t f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,←mul_assoc,rootMultiplicity_mul (mul_ne_zero
      (mul_ne_zero i (pow_ne_zero _ h)) h),ih,Nat.succ_mul,add_assoc]

#print axioms sparse
#print axioms times_power

end Step

end ThreeCubesResearch.NX
