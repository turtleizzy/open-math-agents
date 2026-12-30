import Dec30WTPrice

/-! Strip integral cubes and retain exactly the primes of nonzero valuation modulo three. -/
namespace ThreeCubesResearch.WT

open Finset CubeDetect Monitor AP
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {M C ε : ℝ} {U T : Finset ℤ} {E W : ℤ → ℝ} {p k j : ℕ} {m : ℤ}

variable {i r s t a b : ℕ} {V : Finset (ℕ × ℕ)}

def support (m : ℤ) :=
  m.natAbs.primeFactors.filter (fun p => ¬ 3 ∣ m.natAbs.factorization p)

def volume (m : ℤ) := ∏ p ∈ support m, p

theorem factor (S : Finset ℕ) (e : ℕ → ℕ) :
    ∃ x y z : ℕ, (∏ p ∈ S, p^e p)=x*y^2*z^3 ∧
      x*y=∏ p ∈ S.filter (fun p => ¬ 3 ∣ e p), p := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,1,1,by simp⟩
  | @insert p S n ih =>
    obtain ⟨x,y,z,i,j⟩ := ih
    let u := e p / 3
    rw [prod_insert n,i,filter_insert]
    by_cases a : 3 ∣ e p
    · rw [if_neg (not_not.mpr a)]
      refine ⟨x,y,z*p^u,?_,j⟩
      rw [show e p=u*3 by unfold u; omega,pow_mul]
      ring
    rw [if_pos a,prod_insert (by simp [n]),←j]
    have r : e p=u*3+1 ∨ e p=u*3+2 := by unfold u;omega
    rcases r with h|h
    · refine ⟨x*p,y,z*p^u,?_,by ring⟩
      rw [h,pow_add,pow_mul]
      ring
    refine ⟨x,y*p,z*p^u,?_,by ring⟩
    rw [h,pow_add,pow_mul]
    ring

theorem extract (n : m≠0) :
    ∃ x y z : ℕ, m.natAbs=x*y^2*z^3 ∧ x*y=volume m := by
  have e := Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.mpr n)
  rw [Finsupp.prod,Nat.support_factorization] at e
  obtain ⟨x,y,z,i,j⟩ := factor m.natAbs.primeFactors m.natAbs.factorization
  exact ⟨x,y,z,e.symm.trans i,j⟩

theorem volume_pos (m : ℤ) : 0< volume m :=
  prod_pos fun _ i => (Nat.prime_of_mem_primeFactors (mem_filter.mp i).1).pos

theorem reduce (v : Noncube m) :
    ∃ r z : ℤ, Noncube r ∧ m=r*z^3 ∧ Pair r (volume m) := by
  obtain ⟨x,y,z,h,e⟩ := extract v.ne
  let r := ((x*y^2:ℕ):ℤ)
  have l : (m.natAbs:ℤ)=r*(z:ℤ)^3 := by simpa [r] using congrArg (fun a : ℕ => (a:ℤ)) h
  have b : ∃ d : ℤ, m=r*d^3 := by
    by_cases i : 0≤ m
    · rw [Int.natAbs_of_nonneg i] at l
      exact ⟨z,l⟩
    rw [←Int.natAbs_neg m,Int.natAbs_of_nonneg (by omega : 0≤ -m)] at l
    exact ⟨-(z:ℤ),by linear_combination -l⟩
  obtain ⟨d,k⟩ := b
  refine ⟨r,d,?_,k,x,y,Int.natAbs_natCast _,e⟩
  intro q g
  apply v (q*d)
  rw [mul_pow,g,k,Int.cast_mul,Int.cast_pow]

#print axioms reduce
end

end ThreeCubesResearch.WT
