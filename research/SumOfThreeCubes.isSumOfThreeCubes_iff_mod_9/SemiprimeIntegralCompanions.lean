import SylvesterIntegralCoordinate

/-! Arithmetic for simultaneous prime values in short intervals.
The prime-values and isogeny descent results are external to this module. -/
namespace ThreeCubesResearch.SemiprimeIntegralCompanions

def form {R : Type*} [CommRing R] (p x : R) : R := p^2-3*p*x+3*x^2

theorem factorization {R : Type*} [CommRing R] (p x : R) :
    x^3+(p-x)^3=p*form p x := by unfold form; ring

theorem coordinates_positive {p x : ℤ} (hp : 0<p) (h : form p x < p^2) :
    0<x ∧ 0<p-x := by
  have hh : 0<x*(p-x) := by dsimp [form] at h; nlinarith
  obtain h'|h' := (mul_pos_iff.mp hh)
  · exact h'
  · omega

theorem residual_transfer {p x z s : ℤ} (hs : s=1 ∨ s= -1) :
    (s*x)^3+(s*(p-x))^3+z^3=z^3+s*(p*form p x) := by
  rcases hs with rfl|rfl <;> unfold form <;> ring

/-- This local 3-isogeny class cannot survive at a simple prime divisor
of the twist when the coefficient is a noncube there. -/
theorem kummer_nonresidue {R : Type*} [Field R] {d U V : R}
    (hd : d≠0) (hV : V≠0) (h : d^2*V^3=d*U^3) :
    ∃ r : R, r^3=d := by
  refine ⟨U/V,?_⟩
  field_simp
  apply mul_left_cancel₀ hd
  linear_combination -h

/-- The cubing obstruction in the inert prime calculation. -/
theorem inert_ninth (k : ℤ) :
    ((9*k+2)^2-1)%9=3 ∧ ((9*k+5)^2-1)%9=6 := by
  constructor <;> ring_nf <;> omega

private def sgn (b : Bool) : ℤ := if b then 1 else -1

set_option synthInstance.maxHeartbeats 400000 in
set_option maxSynthPendingDepth 20 in
private theorem tables : (∀ i : Fin 9, i.val≠4 → i.val≠5 →
    ∃ a b z : Fin 3, ((a.val:ℤ)^3+b.val^3+z.val^3)%9=i.val ∧
    ((a.val:ℤ)^3+b.val^3)%3≠0) ∧
    (∀ i : Fin 9, i.val≠3 → i.val≠4 → i.val≠5 → i.val≠6 →
      ∃ s : Bool, ∃ z : Fin 9, ((z.val:ℤ)^3+sgn s*8)%9=i.val) := by
  constructor <;> intro i <;> fin_cases i <;> decide +kernel

/-- Admissibility permits positive-orientation unit semiprime local data.
The rank-one residue 8 also works with a sign off the two hard residues. -/
theorem residues (n : ℤ) (h4 : n%9≠4) (h5 : n%9≠5) :
    (∃ a b z : ℤ, (a^3+b^3+z^3)%9=n%9 ∧ (a^3+b^3)%3≠0) ∧
    (n%9≠3 → n%9≠6 → ∃ s z : ℤ, (s=1 ∨ s= -1) ∧ (z^3+s*8)%9=n%9) := by
  let i : Fin 9 := ⟨(n%9).toNat,by omega⟩
  have hi : (i.val:ℤ)=n%9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  constructor
  · obtain ⟨a,b,z,h⟩ := tables.1 i (by omega) (by omega)
    exact ⟨a.val,b.val,z.val,by simpa [hi] using h⟩
  · intro h3 h6
    obtain ⟨s,z,h⟩ := tables.2 i (by omega) (by omega) (by omega) (by omega)
    exact ⟨sgn s,z.val,by cases s <;> decide,by simpa [hi] using h⟩

theorem hard_example : form (7:ℤ) 2=19 ∧
    (2:ℤ)^3+5^3+(-1)^3=132 ∧ ¬∃ t : ZMod 7, t^3=19 := by decide

theorem inert_example : form (5:ℤ) 2=7 ∧ (2:ℤ)^3+3^3+1^3=36 ∧
    ¬∃ t : ZMod 7, t^3=5 := by decide

end ThreeCubesResearch.SemiprimeIntegralCompanions
#print axioms ThreeCubesResearch.SemiprimeIntegralCompanions.factorization
#print axioms ThreeCubesResearch.SemiprimeIntegralCompanions.coordinates_positive
#print axioms ThreeCubesResearch.SemiprimeIntegralCompanions.residual_transfer
#print axioms ThreeCubesResearch.SemiprimeIntegralCompanions.kummer_nonresidue
#print axioms ThreeCubesResearch.SemiprimeIntegralCompanions.inert_ninth
#print axioms ThreeCubesResearch.SemiprimeIntegralCompanions.residues
#print axioms ThreeCubesResearch.SemiprimeIntegralCompanions.hard_example
#print axioms ThreeCubesResearch.SemiprimeIntegralCompanions.inert_example
