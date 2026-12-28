import Dec28OrientAlign

/-! Primitive norm representations with simultaneous choices at the split primes. -/
namespace ThreeCubesResearch.ResidualTransfer

open EisensteinResidual QuadraticAlgebra

variable {p P : ℕ} {b : ℤ} {A : Eis}

theorem align_prime (D : Eis) (h : Good b P p) (hp : p.Prime) :
    ∃ A : Eis, A.norm=(p:ℤ) ∧ Primitive A ∧ Aligned (p:ℤ) D A := by
  obtain ⟨A,ha,pa⟩ := h.primitive
  by_cases dv : (p:ℤ)∣D.norm
  · obtain ⟨T,hT|hT⟩ := PrimeImage.factor_primary (Nat.prime_iff_prime_int.mp hp) A D ha dv
    · exact ⟨A,ha,pa,(aligned_dvd (show A∣D from ⟨T,hT⟩)).restrict (dvd_of_eq ha.symm)⟩
    have na : (star A).norm=(p:ℤ) := by rwa [QuadraticAlgebra.norm_star]
    exact ⟨star A,na,pa.conj,(aligned_dvd (show star A∣D from ⟨T,hT⟩)).restrict (dvd_of_eq na.symm)⟩
  refine ⟨A,ha,pa,?_⟩
  intro q hq e d
  have : q=p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (by exact_mod_cast e)
  exact (dv (this ▸ d)).elim

theorem Good.aligned {j : ℕ} (h : Good b P j) (D : Eis) :
    ∃ A : Eis, A.norm=(j:ℤ) ∧ Primitive A ∧ Aligned (j:ℤ) D A := by
  induction j using Nat.recOnPrimeCoprime with
  | zero => have := h.pos;omega
  | prime_pow p k hp =>
    by_cases e : k=0
    · subst k
      simp only [pow_zero,Nat.cast_one]
      refine ⟨1,by simp,Primitive.one,?_⟩
      intro q hq d
      exact (hq.not_dvd_one (by exact_mod_cast d)).elim
    have dv : (p:ℤ)∣((p^k:ℕ):ℤ) := by exact_mod_cast dvd_pow_self p e
    obtain ⟨A,na,pa,aa⟩ := align_prime D (h.of_dvd (by exact_mod_cast hp.pos) dv) hp
    rw [Int.natCast_pow]
    exact ⟨A^k,by rw [map_pow,na],pa.pow k,aa.pow e⟩
  | coprime x y hx hy xy ix iy =>
    rw [Int.natCast_mul] at h ⊢
    obtain ⟨A,na,pa,aa⟩ := ix (h.of_dvd (by omega) (dvd_mul_right _ _))
    obtain ⟨B,nb,pb,ab⟩ := iy (h.of_dvd (by omega) (dvd_mul_left _ _))
    refine ⟨A*B,by rw [map_mul,na,nb],pa.mul pb ?_,aa.prod ab⟩
    rw [na,nb,Int.isCoprime_iff_nat_coprime]
    simpa using xy

#print axioms Good.aligned

end ThreeCubesResearch.ResidualTransfer
