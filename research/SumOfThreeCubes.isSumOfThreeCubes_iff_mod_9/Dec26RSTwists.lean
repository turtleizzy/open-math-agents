import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Phase calculations and the local residue computation of Dec26RSTwists. -/

namespace ThreeCubesResearch.RaySufficiency.Twists

section
variable {L : Type*} [CommRing L]

/-- The cyclic three terms in the diagonal of adj(H) Θ H, with the
common factors removed. Here t is the diagonal entry of Θ. -/
theorem phase_one (s p r m l h t w : L) (hw : w^2+w+1=0) :
    (s-(m+l*t+h*t^2)) +
    w^2*((p+w*r)-(m+l*(w*t)+h*(w*t)^2)) +
    w*((p+w^2*r)-(m+l*(w^2*t)+h*(w^2*t)^2)) =
    s-p+2*r-3*l*t := by
  linear_combination (p-m+2*(w-1)*(r-l*t) - h*t^2*(w^3-w+1))*hw

/-- The corresponding terms in the diagonal with Θ². -/
theorem phase_two (s p r m l h t w : L) (hw : w^2+w+1=0) :
    (s-(m+l*t+h*t^2)) +
    w*((p+w*r)-(m+l*(w*t)+h*(w*t)^2)) +
    w^2*((p+w^2*r)-(m+l*(w^2*t)+h*(w^2*t)^2)) =
    s-p-r-3*h*t^2 := by
  linear_combination (p-m+(r-l*t)*(w^2-w+1) - h*t^2*(w-1)*(w^3+2))*hw

end

/-- A test for a unit norm modulo 9. U represents u², T represents b/c.
The two input digits are the residues in the Eisenstein uniformizer
basis after dividing by the leading unit. -/
def test (U T : ℤ) : Bool :=
  [1,-1].any fun sign : ℤ =>
    [-1,0,1].any fun i : ℤ =>
      [-1,0,1].any fun j : ℤ =>
        let x := 1+U*i-3*U^2*j-3*U*i*j
        let y := 2*U*i-6*U*i*j
        decide ((sign*(x*(T-1)+y)-T)%9 = 0 ∧ (sign*(y*T-x)-1)%9 = 0)

set_option maxHeartbeats 800000 in
theorem residue_test : ∀ i j : Fin 3,
    test (1+3*(i.val:ℤ)) (1+3*(j.val:ℤ)) = decide (i=j) := by
  decide +kernel

theorem coordinate_test {e a b c u : ℤ} (he : e = 1 ∨ e = -1)
    (hn : (e+3*a)^3+(e+3*b)^3+(e+3*c)^3 = 3*u) :
    9 ∣ (e+3*b)-u^2*(e+3*c) ↔ 9 ∣ (e+3*a)-(e+3*b) := by
  have hh : 9 ∣ u-e-3*(a+b+c) := by
    rcases he with he | he <;> subst e <;> ring_nf at hn ⊢ <;> omega
  obtain ⟨k,hk⟩ := hh
  have hu : u = e+3*(a+b+c)+9*k := by omega
  rw [hu]
  rcases he with he | he <;> subst e <;> ring_nf <;> omega

#print axioms phase_one
#print axioms phase_two
#print axioms residue_test
#print axioms coordinate_test
end ThreeCubesResearch.RaySufficiency.Twists
