import Dec27TransferBasic
import Dec26Image63Split

/-! Each split prime of the output has a scalar cubic root of the level. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

theorem root_of_split {p : ℕ} (hp : p.Prime) (sp : p%3=1)
    {b : ℤ} {A B : Eis} (hu : ¬ (p:ℤ) ∣ B.norm)
    (h : (p:ℤ) ∣ (D b A B).norm) : ∃ x : ℤ, (p:ℤ) ∣ x^3-b := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g⟩ := PrimeImage.split_reduction sp
  have hz : ∃ φ : Eis →+* ZMod p, φ (D b A B)=0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
    have e : ((D b A B).norm:Eis)=D b A B * star (D b A B) := by
      simpa using algebraMap_norm_eq_mul_star (D b A B)
    rw [←map_intCast g,e,map_mul] at h0
    rcases mul_eq_zero.mp h0 with h1|h2
    · exact ⟨g,h1⟩
    · exact ⟨g.comp (starRingEnd Eis),h2⟩
  obtain ⟨φ,e⟩ := hz
  have nn := InertSymbol.nonzero φ hu
  rw [D,map_sub,map_mul,map_intCast,map_pow,map_pow,sub_eq_zero] at e
  refine ⟨(φ A / φ B).val,(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val,div_pow,e,mul_div_cancel_right₀ _ (pow_ne_zero 3 nn),sub_self]

#print axioms root_of_split

end ThreeCubesResearch.ResidualTransfer
