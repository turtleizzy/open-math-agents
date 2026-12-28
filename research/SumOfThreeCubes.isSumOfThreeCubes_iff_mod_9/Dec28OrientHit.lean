import Dec28OrientChoose

/-! All primitive local pairs on the same norm, with no change of direction restriction. -/
namespace ThreeCubesResearch.ResidualTransfer

open EisensteinResidual QuadraticAlgebra

variable {P M j m k : ℕ} {b Y d T H : ℤ} {D : Eis}

theorem Fan.reduce (h : Fan b P M j k Y d T H) (hj : j≠0) (dv : m∣j) :
    Fan b P M m k Y d T H := by
  intro G t ct U
  obtain ⟨v,hv,ev⟩ := PrimitiveCubicValues.unit_lift
    (pow_ne_zero (k+1) hj) (pow_dvd_pow_of_dvd dv (k+1))
    (show IsCoprime (↑(m^(k+1)):ℤ) t by rw [Int.natCast_pow];exact ct.pow_left)
  rw [Int.natCast_pow] at hv ev
  have cv := hv.of_isCoprime_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero k))
  obtain ⟨C,hc,nc,dc,e,hh⟩ := h G v cv U
  have dd : (m:ℤ)∣j := by exact_mod_cast dv
  exact ⟨C,hc,nc,dc.restrict dd,(e.of_dvd (pow_dvd_pow_of_dvd dd _)).trans ev,hh⟩

theorem Fan.hit (h : Fan b P M m k Y d T H)
    (dv : (m:ℤ)∣H) (ht : IsCoprime (m:ℤ) 3)
    (u : IsCoprime (m:ℤ) (ell D)) (n : D.norm ≡ H [ZMOD (m:ℤ)^(k+1)]) (U : Eis) :
    ∃ C : Eis, Clean b P M Y d C ∧ C.norm=H ∧ Rel ((m:ℤ)^(k+1)) C D ∧
      T^2*ell (C*U)^2≤H*U.norm := by
  obtain ⟨C,hc,nc,g,e,hh⟩ := h D (ell D) u U
  have de : (m:ℤ)∣D.norm := (n.of_dvd (dvd_pow_self _ (by omega))).dvd_iff.mpr dv
  exact ⟨C,hc,nc,g.recover de u ht e (by rw [nc];exact n.symm),hh⟩

#print axioms Fan.hit

end ThreeCubesResearch.ResidualTransfer
