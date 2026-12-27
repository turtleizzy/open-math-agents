import Dec27TransferSwitch

/-! The same primitive norm can be reoriented to any unit sum at all marked powers. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {M m k : ℕ} {d : ℤ} {V A : Eis}

theorem orient_unit (h : (m:ℤ)∣(V*A).norm) (hp : Primitive (V*A))
    (hd : IsCoprime (m:ℤ) d) (ht : IsCoprime (m:ℤ) 3)
    (hs : ∀ U : Eis, IsCoprime ((m^(k+1):ℕ):ℤ) U.norm → Switch M (m^(k+1)) V U) :
    ∃ W : Eis, W.norm=V.norm ∧ Primitive W ∧ Rel M W V ∧
      ell (W*A) ≡ d [ZMOD (m:ℤ)^(k+1)] := by
  obtain ⟨U,cu,e⟩ := pivot_precision h (hp.invertible h ht).1 hd k
  have cp := cu.pow_left (m:=k+1)
  obtain ⟨W,hw,pw,rw,f⟩ := hs U (by rw [Int.natCast_pow];exact cp)
  rw [Int.natCast_pow] at f
  have rel := f.mul (Rel.refl (star U*A))
  have mul : U*star U=(U.norm:Eis) := by simpa using (algebraMap_norm_eq_mul_star U).symm
  rw [show W*U*(star U*A)=U*star U*(W*A) by ring,mul,
    show V*star U*(star U*A)=V*A*star U^2 by ring] at rel
  have z : U.norm*ell (W*A) ≡ ell (V*A*star U^2) [ZMOD (m:ℤ)^(k+1)] := by
    simpa [ell,mul_add] using rel.1.add rel.2
  have y : U.norm*d ≡ ell (V*A*star U^2) [ZMOD (m:ℤ)^(k+1)] := by
    rw [Int.modEq_iff_dvd,mul_comm U.norm d]
    exact e
  exact ⟨W,hw,pw,rw,cancel_mod cp (z.trans y.symm)⟩

#print axioms orient_unit

end ThreeCubesResearch.ResidualTransfer
