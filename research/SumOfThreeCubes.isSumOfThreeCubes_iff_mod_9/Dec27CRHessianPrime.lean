import Dec27CRHessianPatch

/-! At a fixed integral chart one can prescribe the remaining equality
    to all powers of the chosen modulus, with a prime variable. -/
namespace ThreeCubesResearch.CRHessian.Chart
open CRSplit

variable {m b r f : ℤ} {N : ℕ}

theorem normalize (h : Good f r) :
    ∃ d u v : ℤ, 0<d ∧ w f r=d*u ∧ g f r=9*d^2*v ∧ ¬3∣u ∧ ¬3∣v := by
  rcases h.2.2 with ⟨a,⟨v,e⟩,c⟩|⟨⟨u,b⟩,a,⟨v,e⟩,c⟩|⟨⟨u,b⟩,a,⟨v,e⟩,c⟩
  · exact ⟨1,w f r,v,by decide,by simp,by simpa using e,a,by omega⟩
  · exact ⟨3,u,v,by decide,b,by norm_num;exact e,by omega,by omega⟩
  · exact ⟨9,u,v,by decide,b,by norm_num;exact e,by omega,by omega⟩

theorem coprime_of_clean {v : ℤ} (hn : 0<N) (h : ¬3∣v)
    (e : ∀ l : ℕ, l.Prime → l≤N → l≠3 → ¬(l:ℤ)∣v) :
    IsCoprime v (N:ℤ) := by
  apply IsCoprime.symm
  apply coprime_of_prime
  intro l hl d
  by_cases h3 : l=3
  · subst l
    exact h
  exact e l hl (Nat.le_of_dvd hn (by exact_mod_cast d)) h3

theorem prime_ratio (hn : 0<N) {u v : ℤ} (hu : IsCoprime u (N:ℤ))
    (hv : IsCoprime v (N:ℤ)) (P j : ℕ) :
    ∃ l : ℕ, P<l ∧ l.Prime ∧ v*l ≡ u^2 [ZMOD (N:ℤ)^j] := by
  let M := N^j
  have hM : 0<M := pow_pos hn _
  obtain ⟨a,b,e⟩ : IsCoprime v (M:ℤ) := by
    unfold M
    rw [Nat.cast_pow]
    exact hv.pow_right
  have ha : IsCoprime a (M:ℤ) := ⟨v,b,by linear_combination e⟩
  have h : IsCoprime u (M:ℤ) := by
    unfold M
    rw [Nat.cast_pow]
    exact hu.pow_right
  obtain ⟨l,gt,hl,he⟩ := Nat.forall_exists_prime_gt_and_zmodEq P
    (q:=M) (a:=a*u^2) hM.ne' (ha.mul_left h.pow_left)
  refine ⟨l,gt,hl,?_⟩
  rw [←Nat.cast_pow]
  apply (he.mul_left v).trans
  rw [Int.modEq_iff_dvd]
  exact ⟨b*u^2,by linear_combination -u^2*e⟩

theorem Sample.primes (h : Sample m b r N) (hn : 0<N) :
    w (m*b^3) r ≠ 0 ∧ g (m*b^3) r ≠ 0 ∧ ∀ P i : ℕ, ∃ l : ℕ,
      P<l ∧ l.Prime ∧ g (m*b^3) r*l ≡ 9*(b*w (m*b^3) r)^2 [ZMOD (N:ℤ)^i] := by
  obtain ⟨d,u,v,hd,ew,eg,nu,nv⟩ := normalize h.good
  have cp : IsCoprime b (N:ℤ) := coprime_of_clean hn h.nz
    (fun l hl bound ne => (h.clean l hl bound ne).1)
  have cu : IsCoprime u (N:ℤ) := coprime_of_clean hn nu (by
    intro l hl bound ne du
    exact (h.clean l hl bound ne).2.1 (by rw [ew];exact dvd_mul_of_dvd_right du d))
  have cv : IsCoprime v (N:ℤ) := coprime_of_clean hn nv (by
    intro l hl bound ne dv
    exact (h.clean l hl bound ne).2.2 (by rw [eg];exact dvd_mul_of_dvd_right dv _))
  have un : u≠0 := fun h => nu (h.symm ▸ dvd_zero 3)
  have vn : v≠0 := fun h => nv (h.symm ▸ dvd_zero 3)
  refine ⟨by rw [ew];positivity,by rw [eg];positivity,?_⟩
  intro P i
  obtain ⟨l,gt,hl,e⟩ := prime_ratio hn (cp.mul_left cu) cv P i
  refine ⟨l,gt,hl,?_⟩
  rw [eg,ew,mul_assoc]
  convert e.mul_left (9*d^2) using 1
  ring

#print axioms normalize
#print axioms coprime_of_clean
#print axioms prime_ratio
#print axioms Sample.primes
end ThreeCubesResearch.CRHessian.Chart
