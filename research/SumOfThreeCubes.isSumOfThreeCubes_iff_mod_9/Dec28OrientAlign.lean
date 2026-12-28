import Dec27TransferSimultaneous

/-! Choose a branch of the split norm at each prime of a prescribed divisor. -/
namespace ThreeCubesResearch.ResidualTransfer

open EisensteinResidual QuadraticAlgebra

variable {m n b : ℤ} {p P : ℕ} {A B D : Eis}

def Aligned (m : ℤ) (D A : Eis) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℤ)∣m → (p:ℤ)∣D.norm → Rel p (A*star D) 0

theorem Aligned.restrict (g : Aligned m D A) (dv : n∣m) : Aligned n D A :=
  fun p hp q => g p hp (q.trans dv)

theorem Aligned.extend (h : Aligned m D A) (B : Eis) : Aligned m D (A*B) := by
  intro p hp a d
  rw [mul_right_comm]
  simpa only [zero_mul] using (h p hp a d).mul (Rel.refl B)

theorem Aligned.left (h : Aligned m D A) (B : Eis) : Aligned m D (B*A) := by
  rw [mul_comm];exact h.extend _

theorem Aligned.prod (g : Aligned m D A) (h : Aligned n D B) : Aligned (m*n) D (A*B) := by
  intro p hp dv
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd dv).elim
    ((g.extend B) p hp) ((h.left A) p hp)

theorem Aligned.pow {k : ℕ} (h : Aligned m D A) (hk : k≠0) :
    Aligned (m^k) D (A^k) := by
  intro p hp dv
  rw [show A^k=A*A^(k-1) by rw [←pow_succ',Nat.sub_add_cancel (by omega)]]
  exact (h.extend _) p hp ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow dv)

theorem aligned_dvd (h : A∣D) : Aligned A.norm D A := by
  obtain ⟨T,rfl⟩ := h
  intro p hp dv _
  have e : A*star A=(A.norm:Eis) := by simpa using (algebraMap_norm_eq_mul_star A).symm
  rw [star_mul,mul_left_comm,e]
  have m := Rel.cast (Int.modEq_zero_iff_dvd.mpr dv)
  simpa only [Int.cast_zero,mul_zero] using (Rel.refl (star T)).mul m

#print axioms aligned_dvd

end ThreeCubesResearch.ResidualTransfer
