import Dec27TransferPrimitive

/-! Every eligible norm has a primitive representation. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {P p : ℕ} {b d : ℤ} {C : Eis}

theorem prime_part (h : Good b P C.norm) (hp : p.Prime) (dv : (p:ℤ)∣C.norm) :
    ∃ A B : Eis, C=A*B ∧ A.norm=(p:ℤ) ∧ Primitive A := by
  have gp := h.of_dvd (by exact_mod_cast hp.pos : 0<(p:ℤ)) dv
  obtain ⟨A,ha⟩ := gp.represent
  have hu := primitive_prime hp (h.prime p hp dv).2.1 ha
  obtain ⟨B,e|e⟩ := PrimeImage.factor_primary (Nat.prime_iff_prime_int.mp hp) A C ha dv
  · exact ⟨A,B,e,ha,hu⟩
  exact ⟨star A,B,e,by rwa [QuadraticAlgebra.norm_star],hu.conj⟩

theorem primitive_unit (e : C.norm=1) : Primitive C := by
  refine ⟨star C,0,?_⟩
  rw [zero_mul,add_zero,mul_comm,←algebraMap_norm_eq_mul_star,e,map_one]

theorem primitive_nat (n : ℕ) (h : Good b P n) :
    ∃ C : Eis, C.norm=(n:ℤ) ∧ Primitive C := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => have := h.pos;omega
  | prime_pow p k hp =>
    by_cases e : k=0
    · subst k;exact ⟨1,by simp,Primitive.one⟩
    have dv : (p:ℤ)∣((p^k:ℕ):ℤ) := by exact_mod_cast dvd_pow_self p e
    obtain ⟨A,ha⟩ := (h.of_dvd (by exact_mod_cast hp.pos : 0<(p:ℤ)) dv).represent
    exact ⟨A^k,by rw [map_pow,ha,Int.natCast_pow],(primitive_prime hp (h.prime p hp dv).2.1 ha).pow k⟩
  | coprime x y hx hy xy ix iy =>
    rw [Int.natCast_mul] at h ⊢
    obtain ⟨A,ha,pa⟩ := ix (h.of_dvd (by omega) (dvd_mul_right _ _))
    obtain ⟨B,hb,pb⟩ := iy (h.of_dvd (by omega) (dvd_mul_left _ _))
    refine ⟨A*B,by rw [map_mul,ha,hb],pa.mul pb ?_⟩
    rw [ha,hb,Int.isCoprime_iff_nat_coprime]
    simpa using xy

theorem Good.primitive (h : Good b P d) : ∃ C : Eis, C.norm=d ∧ Primitive C := by
  have hd := Int.natAbs_of_nonneg h.pos.le
  obtain ⟨C,hc,pc⟩ := primitive_nat (b:=b) (P:=P) d.natAbs (by rw [hd];exact h)
  exact ⟨C,hc.trans hd,pc⟩

#print axioms Good.primitive
#print axioms prime_part

end ThreeCubesResearch.ResidualTransfer
