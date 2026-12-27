import Dec27TransferPivot

/-! Prescribing an Eisenstein unit at a split prime, including all higher digits. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {p : ℕ} {b m : ℤ} {A B U V : Eis}

theorem rel_dvd : Rel m A B ↔ (m:Eis) ∣ B-A := by
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨x,hx⟩ := Int.modEq_iff_dvd.mp ha
    obtain ⟨y,hy⟩ := Int.modEq_iff_dvd.mp hb
    exact ⟨⟨x,y⟩,by ext <;> simp [hx,hy]⟩
  rintro ⟨Q,hQ⟩
  exact ⟨Int.modEq_iff_dvd.mpr ⟨Q.re,by simpa using congrArg QuadraticAlgebra.re hQ⟩,
    Int.modEq_iff_dvd.mpr ⟨Q.im,by simpa using congrArg QuadraticAlgebra.im hQ⟩⟩

theorem algebra_coprime (h : IsCoprime m U.norm) : IsCoprime (m:Eis) U := by
  have e := h.map (algebraMap ℤ Eis)
  rw [algebraMap_norm_eq_mul_star] at e
  simpa using e.of_mul_right_left

theorem thicken (hv : Rel m V U) (hu : IsCoprime m U.norm) (ht : IsCoprime m 3)
    (k : ℕ) : ∃ T : Eis, Rel (m^(k+1)) (V*T^3) U := by
  induction k with
  | zero => exact ⟨1,by simpa using hv⟩
  | succ k ih =>
    obtain ⟨T,e⟩ := ih
    have h1 : IsCoprime (m:Eis) 3 := by simpa using ht.map (algebraMap ℤ Eis)
    have h2 := algebra_coprime (cop_mod hu (e.of_dvd (dvd_pow_self _ (Nat.succ_ne_zero k))).norm.symm)
    obtain ⟨u,v,h⟩ := h1.mul_right h2
    rw [rel_dvd,Int.cast_pow] at e
    obtain ⟨q,hq⟩ := e
    refine ⟨T*(1+(m:Eis)^(k+1)*(v*q)),?_⟩
    rw [rel_dvd,Int.cast_pow]
    let a := (m:Eis)^k
    refine ⟨u*q-a*(V*T^3)*(v*q)^2*(3+a*m*(v*q)),?_⟩
    rw [pow_succ,pow_succ]
    rw [pow_succ] at hq
    unfold a
    linear_combination hq-((m:Eis)^k*m*q)*h

theorem split_unit (hp : p.Prime) (sp : p%3=1) (nb : ¬(p:ℤ)∣b)
    (hu : IsCoprime (p:ℤ) U.norm) (k : ℕ) :
    ∃ A B C E T : Eis, Rel ((p:ℤ)^(k+1)) (D b A B*D b C E*T^3) U := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A,B,C,E,h⟩ := CRSplit.Full.split_product sp nb U
  have ct : IsCoprime (p:ℤ) 3 := by
    apply (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr
    exact_mod_cast mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by omega)
  exact ⟨A,B,C,E,thicken h hu ct k⟩

#print axioms split_unit

end ThreeCubesResearch.ResidualTransfer
