import SquarefreeCubicDistribution
import SquarefreeSieveModuli

/-! Every squarefree monomial moment of the actual integer grid. -/
namespace ThreeCubesResearch.SquarefreeCubicDensities
open Finset

def actualHit (a b c d : ℤ) (z : ℕ×ℕ) (p : ℕ) := decide ((p:ℤ)∣value a b c d (z.1:ℤ) (z.2:ℤ))
noncomputable def density (a b c d : ℤ) (p : ℕ) : ℝ := rho a b c d p/(p:ℝ)^2

theorem cubic_moment (a b c d : ℤ) (X : ℕ) (P : Finset ℕ) (prime : ∀p∈P,p.Prime) :
    let q := ∏p∈P,p
    |(∑z∈(Ico X (2*X) ×ˢ Ico X (2*X)), ∏p∈P, (if actualHit a b c d z p then (1:ℝ) else 0)) -
      X^2*(∏p∈P,density a b c d p)| ≤ rho a b c d q*(2*((X:ℝ)/q)+1) := by
  dsimp only
  let q := ∏p∈P,p
  have : NeZero q := ⟨Finset.prod_ne_zero_iff.mpr (fun p hp => (prime p hp).ne_zero)⟩
  have ind (z : ℕ×ℕ) : (∏p∈P,if actualHit a b c d z p then (1:ℝ) else 0)=
      if (q:ℤ)∣value a b c d (z.1:ℤ) (z.2:ℤ) then 1 else 0 := by
    by_cases h : (q:ℤ)∣value a b c d (z.1:ℤ) (z.2:ℤ)
    · rw [if_pos h];apply prod_eq_one;intro p hp
      simp [actualHit,(modulus_dvd P prime _).mp h p hp]
    · rw [if_neg h];rw [modulus_dvd P prime _] at h
      push Not at h;obtain ⟨p,hp,miss⟩ := h
      apply prod_eq_zero hp; simp [actualHit,miss]
  have total : (∑z∈(Ico X (2*X) ×ˢ Ico X (2*X)), ∏p∈P, (if actualHit a b c d z p then (1:ℝ) else 0))=
      (counted a b c d X q).card := by
    simp_rw [ind]; simp [counted,Finset.sum_boole]
  have model : (∏p∈P,density a b c d p)=(rho a b c d q:ℝ)/(q:ℝ)^2 := by
    dsimp [density,q];rw [rho_modulus a b c d P prime]
    push_cast
    rw [prod_div_distrib,prod_pow]
  have R := finite_remainder a b c d X q
  rw [total,model]
  change |((counted a b c d X q).card:ℝ)-X^2*((rho a b c d q:ℝ)/(q:ℝ)^2)|≤(rho a b c d q:ℝ)*(2*((X:ℝ)/q)+1)
  rw [rho_pos_mod]
  rw [show (X:ℝ)^2*((roots q a b c d).card/(q:ℝ)^2)=(roots q a b c d).card*((X:ℝ)/q)^2 by rw [div_pow];ring]
  have bound := (Rat.cast_le (K:=ℝ)).mpr R
  push_cast at bound
  exact bound

#print axioms cubic_moment
end ThreeCubesResearch.SquarefreeCubicDensities
