import Dec26Image63Prime
import Dec26StrictTangent

/-! The exact local tangent test at three and the simultaneous cubic
residue tests on one and the same least pair. -/

namespace ThreeCubesResearch.StrictThree
open PrimeImage LocalHalf

variable {p : ℕ} (hp : p.Prime) (h7 : p%9=7)
include hp h7

theorem least {x y : ℚ} (m : MinimalPair p x y) :
    x.den=y.den ∧
    (3 ∣ x.den ↔ Tangent (p:ℚ_[3]) (x:ℚ_[3]) (y:ℚ_[3])) ∧
    (2 ∣ x.den ↔ ∃ u : ZMod p, u^3=2) ∧
    ∀ q : ℕ, q.Prime → q≠3 → q≠p → q∣x.den →
      (q%3=2 ∨ ∃ a : ZMod q, a^3=p) → ∃ u : ZMod p, u^3=q := by
  obtain ⟨e,h₂,_,h⟩ := least_restrictions hp h7 m
  have t := tangent_iff (D:=(p:ℤ)) (by omega) (x:=x) (y:=y) (by simpa using m.1)
  exact ⟨e,by simpa using t.symm,h₂,h⟩

/-- The input over Q₃ is that this least pair is outside the doubles.
No class field theory or rank hypothesis is hidden in that input. -/
theorem simultaneous {x y : ℚ} (m : MinimalPair p x y)
    (ht : ¬ Tangent (p:ℚ_[3]) (x:ℚ_[3]) (y:ℚ_[3]))
    (nc : ∀ u : ZMod p, u^3≠2) {S : Set ℕ}
    (good : ∀ q ∈ S, q.Prime ∧ q≠3 ∧ q≠p ∧ (q%3=2 ∨ ∃ a : ZMod q, a^3=p)
       ∧ (∀ u : ZMod p, u^3≠q)) :
    x.den=y.den ∧ Nat.Coprime x.den 6 ∧ Nat.Coprime y.den 6 ∧
      ∀ q ∈ S, ¬q∣x.den ∧ ¬q∣y.den := by
  obtain ⟨e,h₃,h₂,h⟩ := least hp h7 m
  have a := mt h₃.mp ht
  have b : ¬ 2 ∣ x.den := fun hd => let ⟨u,hu⟩ := h₂.mp hd; nc u hu
  have c : Nat.Coprime x.den 6 := by
    rw [show (6:ℕ) = 2*3 by rfl, Nat.coprime_mul_iff_right]
    exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr b).symm,
      (Nat.prime_three.coprime_iff_not_dvd.mpr a).symm⟩
  refine ⟨e,c,e ▸ c,?_⟩
  intro q hq
  obtain ⟨pr,n,np,f,k⟩ := good q hq
  have l : ¬q∣x.den := fun hd => let ⟨u,hu⟩ := h q pr n np hd f; k u hu
  exact ⟨l,e ▸ l⟩

end ThreeCubesResearch.StrictThree
