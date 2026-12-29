import Dec29MapThreeTransfer

/-! Tracking the top degree of a norm under specializations of a conic pencil. -/
namespace ThreeCubesResearch.MapThree

open Polynomial

variable {K : Type*} [Field K]

def Top (P : K[X]) (n : ℕ) (a : K) : Prop :=
  P.natDegree ≤ n ∧ P.coeff n=a

theorem Top.mul {P Q : K[X]} {n m : ℕ} {a b : K}
    (hp : Top P n a) (hq : Top Q m b) : Top (P*Q) (n+m) (a*b) := by
  obtain ⟨pn,rfl⟩ := hp
  obtain ⟨qm,rfl⟩ := hq
  have h := natDegree_mul_le (p:=P) (q:=Q)
  refine ⟨h.trans (Nat.add_le_add pn qm),?_⟩
  rcases pn.eq_or_lt with rfl | pn
  · rcases qm.eq_or_lt with rfl | qm
    · exact coeff_mul_degree_add_degree P Q
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : (P*Q).natDegree < P.natDegree+m),
        coeff_eq_zero_of_natDegree_lt qm,mul_zero]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : (P*Q).natDegree < n+m),
      coeff_eq_zero_of_natDegree_lt pn,zero_mul]

theorem Top.sq {P : K[X]} {n : ℕ} {a : K} (h : Top P n a) :
    Top (P^2) (2*n) (a^2) := by
  rw [pow_two,two_mul,pow_two]
  exact h.mul h

theorem norm_top {P Q B : K[X]} {d : ℕ} {a b c : K}
    (hp : Top P (d+1) a) (hb : Top B d b) (hq : Top Q 2 c)
    (hn : a^2 ≠ c*b^2) : (P^2-Q*B^2).natDegree=2*(d+1) := by
  obtain ⟨h1,h2⟩ := hp.sq
  have h := hq.mul hb.sq
  rw [show 2+2*d=2*(d+1) by omega] at h
  apply natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_sub_le _ _).trans (max_le h1 h.1))
  rw [coeff_sub,h2,h.2]
  exact sub_ne_zero.mpr hn

theorem odd_lead [Infinite K] {P Q B : K[X]}
    (hn : P ≠ 0 ∨ B ≠ 0) (hq : Q.natDegree=3) :
    ∃ t : K, (eval t P)^2 ≠ (eval t Q)*(eval t B)^2 := by
  by_contra he
  have h : P^2=Q*B^2 := by
    apply Polynomial.funext
    intro t
    rw [eval_pow,eval_mul,eval_pow]
    exact not_not.mp (fun hh => he ⟨t,hh⟩)
  have hq0 : Q ≠ 0 := by rintro rfl; simp at hq
  have hb : B≠0 := by
    rintro rfl
    have hp : P=0 := eq_zero_of_pow_eq_zero (n:=2) (by simpa using h)
    simp [hp] at hn
  have d := congrArg natDegree h
  rw [natDegree_pow,natDegree_mul hq0 (pow_ne_zero 2 hb),natDegree_pow,hq] at d
  omega

#print axioms norm_top
#print axioms odd_lead

end ThreeCubesResearch.MapThree
