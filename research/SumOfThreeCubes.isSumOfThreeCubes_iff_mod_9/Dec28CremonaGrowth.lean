import Dec28CremonaDegree
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The intersection-number inequality for a birational map carrying a smooth cubic to a smooth cubic. -/
namespace ThreeCubesResearch.Cremona

open Polynomial

theorem growth {f g h : ℚ[X]} (id : f^3 + g^3 + h^3 = X)
    (deg : g.natDegree = f.natDegree) (lt : h.natDegree < f.natDegree)
    {ι : Type*} (s : Finset ι) (weight mult : ι → ℕ) {m a : ℕ}
    (big : 2 ≤ m) (atOrigin : a < m)
    (total : ∑ i ∈ s, weight i = 3*(m-1))
    (branches : ∑ i ∈ s, weight i * mult i ≤
      a + ∑ i ∈ s, weight i * (f.natDegree - h.natDegree)) :
    f.natDegree + (m-1)*((f+g).natDegree-1) + ∑ i ∈ s, weight i * mult i ≤
      m*f.natDegree := by
  obtain ⟨b,d⟩ := deficit id deg lt
  rw [← Finset.sum_mul, total] at branches
  have h₁ : m * f.natDegree = f.natDegree + (m-1) * f.natDegree := by
    nth_rw 1 [show m=1+(m-1) by omega]
    ring
  have h₂ : (m-1) * f.natDegree = 3*(m-1)*(f.natDegree-h.natDegree) +
      (m-1) + (m-1)*((f+g).natDegree-1) := by
    have E : 3*(f.natDegree-h.natDegree) + 1 + ((f+g).natDegree-1) = f.natDegree := by omega
    exact (congrArg (fun x => (m-1)*x) E.symm).trans (by ring)
  omega

end ThreeCubesResearch.Cremona
