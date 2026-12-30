import Dec30QCSftShare
import Dec30QCSftPadic

/-! Local completeness for a sparse family with a common real norm factor. -/
namespace ThreeCubesResearch.QC

namespace Sft

open CubicPath PrimeDenominatorForms CubicValueCRT

variable {n b k m t s : ℤ} {p : ℕ}

theorem shifted_local_iff (n : ℤ) :
    ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) ↔
    ∀ B : ℕ, ∃ k : ℤ, (B:ℤ) < |k| ∧
      Irreducible (polynomial 1 (3*(k^2-2*k-1)) (3*(3*k+1)) (-1)) ∧
      Admits k n ∧ (∀ (p : ℕ) [Fact p.Prime],
        ∃ t s : ℤ_[p], G (k:ℤ_[p]) t s=(n:ℤ_[p])) ∧ Rich k n ∧
      ∀ M : ℕ, M ≠ 0 → ∀ L : ℕ,
        ∃ m x y z : ℤ, (L:ℤ)^3 < m ∧ m ≡ n [ZMOD (M:ℤ)] ∧ (¬∃ i : ℤ, i^3=m) ∧
          (L:ℤ) < x ∧ (L:ℤ) < y+z ∧ x+y=k*(x+2*(y+z)) ∧ Share m x y z := by
  constructor
  · intro h B
    obtain ⟨k,l,f,a⟩ := family h (B+8)
    have r := a.rich (by omega)
    exact ⟨k,by omega,f,a,a.padic,r,r.neighbors⟩
  intro h
  obtain ⟨k,_,_,a,_⟩ := h 0
  exact necessary a

#print axioms shifted_local_iff
#print axioms transfer
#print axioms share_iff
#print axioms companion

end Sft

end ThreeCubesResearch.QC
