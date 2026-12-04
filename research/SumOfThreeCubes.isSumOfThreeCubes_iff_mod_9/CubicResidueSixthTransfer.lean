import RoughSixthPowerTransfer
import CubicResidueSixthSupply

/-! Sixth-power cancellation only at primes where the normalized level is a cube. -/
namespace ThreeCubesResearch.CubicResidueSixthTransfer
open SumOfThreeCubes RoughSixthPowerTransfer

def CubeResidue (p : ℕ) (h : ℤ) := ∃ x : ℤ, (p:ℤ)∣h-x^3

def ResidueTransfer : Prop := ∃ B : ℕ, ∀ (p e : ℕ) (h : ℤ), p.Prime → B<p →
    ¬(p:ℤ)∣72*h → CubeResidue p h →
    IsSumOfThreeCubes ((p:ℤ)^(6*e)*(72*h)) → IsSumOfThreeCubes (72*h)

theorem twist_residue {p : ℕ} {h : ℤ} (q : ℕ) (hr : CubeResidue p h) :
    CubeResidue p ((q:ℤ)^6*h) := by
  obtain ⟨x,v,eq⟩ := hr
  exact ⟨(q:ℤ)^2*x,(q:ℤ)^6*v,by linear_combination (q:ℤ)^6*eq⟩

theorem fixed_multiple (ht : ResidueTransfer) (h : ℤ) : IsSumOfThreeCubes (72*h) := by
  by_cases hz : h=0
  · exact ⟨0,0,0,by simp [hz]⟩
  obtain ⟨B,cancel⟩ := ht
  have nz : 72*h≠0 := mul_ne_zero (by norm_num) hz
  obtain ⟨d,hd,hc,hy,roots⟩ := CubicResidueSixthSupply.exists_avoiding h
    (B.factorial*(72*h).natAbs) (Nat.mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.mpr nz))
  apply clear_power_twists 6 (72*h) d hd _ hy
  intro p e q hp hpd _ hpq
  obtain ⟨hb,hn⟩ := prime_above_cutoff hc hp hpd
  have eq : (q:ℤ)^6*(72*h)=72*((q:ℤ)^6*h) := by ring
  have good := coprime_power 6 hp hpq hn
  rw [eq] at good ⊢
  exact cancel p e _ hp hb good (twist_residue q (roots p hp hpd))

theorem residue_iff_all_multiples :
    ResidueTransfer ↔ ∀ h : ℤ, IsSumOfThreeCubes (72*h) :=
  ⟨fixed_multiple, fun all => ⟨3,fun _ _ h _ _ _ _ _ => all h⟩⟩

theorem equivalence :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
      FixedTransfer ∧ ResidueTransfer := by
  rw [RoughSixthPowerTransfer.equivalence,good_iff_all_fixed_multiples,residue_iff_all_multiples]

#print axioms equivalence
end ThreeCubesResearch.CubicResidueSixthTransfer
