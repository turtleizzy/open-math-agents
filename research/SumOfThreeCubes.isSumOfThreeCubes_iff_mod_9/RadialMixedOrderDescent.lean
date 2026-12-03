module

public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.Int.GCD

namespace ThreeCubesResearch.RadialMixedOrderDescent

/-- The source T maps to zero in the residual group modulo the boundary.
Its translated m-cover reaches an integral residue iff the exponent of
that quotient fails to divide m. -/
public theorem translated_cover {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    (f : G →+ A) (hf : Function.Surjective f) (T : G) (hT : f T=0) (m : ℕ) :
    (∃ R : G, f (T+m • R) ≠ 0) ↔ ¬ AddMonoid.exponent A ∣ m := by
  rw [AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
  simp only [map_add, map_nsmul, hT, zero_add, not_forall]
  constructor
  · rintro ⟨R,hR⟩
    exact ⟨f R,hR⟩
  · rintro ⟨a,ha⟩
    obtain ⟨R,rfl⟩ := hf a
    exact ⟨R,ha⟩

public theorem cyclic_quotient {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    [IsAddCyclic A] [Finite A] (f : G →+ A) (hf : Function.Surjective f)
    (T : G) (hT : f T=0) (m : ℕ) :
    (∃ R : G, f (T+m • R) ≠ 0) ↔ ¬ Nat.card A ∣ m := by
  rw [translated_cover f hf T hT, IsAddCyclic.exponent_eq_card]

/-- One torsion displacement works simultaneously for every multiplier
prime to the specified exponent. -/
public theorem torsion_lift {G : Type*} [AddCommGroup G] (W : G) (m e : ℤ)
    (he : e • W=0) (hm : m.gcd e=1) : ∃ R : G, m • R = W := by
  have hb : m*m.gcdA e + e*m.gcdB e=1 := by
    rw [←Int.gcd_eq_gcd_ab, hm]
    rfl
  refine ⟨m.gcdA e • W, ?_⟩
  calc
    m • m.gcdA e • W = (m*m.gcdA e) • W := smul_smul _ _ _
    _ = (m*m.gcdA e+e*m.gcdB e) • W := by
      rw [add_smul, mul_comm e, ←smul_smul (m.gcdB e) e W, he, smul_zero, add_zero]
    _ = W := by rw [hb, one_smul]

end ThreeCubesResearch.RadialMixedOrderDescent
#print axioms ThreeCubesResearch.RadialMixedOrderDescent.translated_cover
#print axioms ThreeCubesResearch.RadialMixedOrderDescent.cyclic_quotient
#print axioms ThreeCubesResearch.RadialMixedOrderDescent.torsion_lift
