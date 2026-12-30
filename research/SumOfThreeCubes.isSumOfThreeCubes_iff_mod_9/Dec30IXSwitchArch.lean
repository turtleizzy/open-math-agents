import Mathlib

/-! The common archimedean denominator at two meeting quadratics. -/
namespace ThreeCubesResearch.IX.Switch

open Polynomial

theorem common_part {R : Type*} [CommRing R] {p q D L M : R}
    {a b : ℕ} (hc : IsCoprime p q)
    (hl : D ∣ p^a*L) (hr : D ∣ q^b*M) : D ∣ L*M := by
  have hc' : IsCoprime (p^a) (q^b) := hc.pow
  obtain ⟨u,v,huv⟩ := hc'
  obtain ⟨x,hx⟩ := hl
  obtain ⟨y,hy⟩ := hr
  use u*x*M+v*y*L
  calc
    L*M = (u*p^a+v*q^b)*(L*M) := by rw [huv,one_mul]
    _ = u*(p^a*L)*M+v*(q^b*M)*L := by ring
    _ = _ := by rw [hx,hy]; ring

/-- Divide two leading crosses by a common archimedean denominator.
The two primitive quadratics in the meeting frame are coprime there. -/
theorem common_degree {K : Type*} [Field K] {p q D L M : K[X]} {a b : ℕ}
    (hc : IsCoprime p q) (hl : D ∣ p^a*L) (hr : D ∣ q^b*M)
    (hL : L ≠ 0) (hM : M ≠ 0) (dL : L.natDegree ≤ 1) (dM : M.natDegree ≤ 1) :
    D.natDegree ≤ 2 := by
  have h := Polynomial.natDegree_le_of_dvd (common_part hc hl hr) (mul_ne_zero hL hM)
  have h' : (L*M).natDegree ≤ 1+1 := natDegree_mul_le.trans (Nat.add_le_add dL dM)
  exact h.trans h'

#print axioms common_part
#print axioms common_degree

end ThreeCubesResearch.IX.Switch
