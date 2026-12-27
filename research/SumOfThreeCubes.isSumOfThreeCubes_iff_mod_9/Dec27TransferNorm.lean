import Dec27TransferLocal

/-! Representing good integers as norms and inverting their factors modulo the prescription. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {P M : ℕ} {b d : ℤ} {C : Eis}

theorem Good.coprime (h : Good b P d) (r : Range b P M) : IsCoprime (M:ℤ) d :=
  CRSplit.coprime_of_prime (fun p hp hM => h.free p hp ((r.primes hp).mp hM))

theorem Good.euler (h : Good b P d) (r : Range b P M) :
    d^M.totient ≡ 1 [ZMOD M] := by
  have hd : d.natAbs.Coprime M := by
    simpa using Int.isCoprime_iff_nat_coprime.mp (h.coprime r).symm
  have e := Int.natCast_modEq_iff.mpr (Nat.ModEq.pow_totient hd)
  rwa [Int.natCast_pow,Int.natAbs_of_nonneg h.pos.le,Int.natCast_one] at e

theorem inverse (r : Range b P M) (hc : Good b P C.norm) :
    ∃ V : Eis, Good b P V.norm ∧ Rel M (C*V) 1 := by
  let k := M.totient-1
  have e : C*star C=(C.norm:Eis) := by simpa using (algebraMap_norm_eq_mul_star C).symm
  refine ⟨star C*(C.norm:Eis)^k,?_,?_⟩
  · rw [map_mul,QuadraticAlgebra.norm_star,map_pow,norm_intCast,Int.cast_id]
    exact hc.mul ((hc.pow 2).pow k)
  · have hk : k+1=M.totient := Nat.sub_add_cancel (Nat.totient_pos.mpr r.pos)
    rw [←mul_assoc,e,←pow_succ',hk]
    simpa using Rel.cast (hc.euler r)

theorem norm_nat (n : ℕ) (h : Good b P n) : ∃ T : Eis, T.norm=(n:ℤ) := by
  induction n using Nat.recOnMul with
  | zero => exact (lt_irrefl 0 (by simpa using h.pos : (0:ℤ)<0)).elim
  | one => exact ⟨1,by simp⟩
  | prime p hp =>
    have : Fact p.Prime := ⟨hp⟩
    have sp := (h.prime p hp (dvd_refl _)).2.1
    have dv : 3 ∣ Fintype.card (ZMod p)-1 := by rw [ZMod.card];omega
    obtain ⟨χ,ho⟩ := MulChar.exists_mulChar_orderOf (ZMod p) dv CubicJacobi.primitive_root
    exact ⟨_,CubicJacobi.norm_sum ho⟩
  | mul u v iu iv =>
    have hh : 0<u*v := by exact_mod_cast h.pos
    rw [Int.natCast_mul] at h ⊢
    obtain ⟨S,hs⟩ := iu (h.of_dvd (by exact_mod_cast Nat.pos_of_mul_pos_right hh)
      (dvd_mul_right _ _))
    obtain ⟨T,ht⟩ := iv (h.of_dvd (by exact_mod_cast Nat.pos_of_mul_pos_left hh)
      (dvd_mul_left _ _))
    exact ⟨S*T,by rw [map_mul,hs,ht]⟩

theorem Good.represent (h : Good b P d) : ∃ T : Eis, T.norm=d := by
  have hd := Int.natAbs_of_nonneg h.pos.le
  obtain ⟨T,ht⟩ := norm_nat (b:=b) (P:=P) d.natAbs (by rw [hd];exact h)
  exact ⟨T,ht.trans hd⟩

#print axioms inverse
#print axioms Good.represent

end ThreeCubesResearch.ResidualTransfer
