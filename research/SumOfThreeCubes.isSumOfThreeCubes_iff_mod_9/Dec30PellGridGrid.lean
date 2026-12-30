import Dec30PellGridExponent
import Dec30PellGridStable

/-! Simultaneous conditions at new primes leave a dense integral family and allow finite exclusions. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

def More (S : Finset ℕ) (t : ℕ → ℤ) : Test :=
  fun a b c _ => ∀ p ∈ S, Local (p:ℤ) (t p*a) ∧
    Local (p:ℤ) (t p*b) ∧ Local (p:ℤ) (t p*c)

namespace Seed
variable (s : Seed n P) {S : Finset ℕ} {m : ℕ → ℕ} {t : ℕ → ℤ}

theorem point (per : ∀ p ∈ S, s.Period p (m p)) (h : s.Supply S m t) :
    ∃ a b c d, Mixed n a b c d ∧ P a b c d ∧ Checks S t a b c d := by
  obtain ⟨k,w⟩ := s.exponent _ _ _ per h
  obtain ⟨a,b,c,d,b0,g,x,y⟩ := s.decode k
  refine ⟨a,b,c,d,b0,g,fun p hp => w p hp _ _ _ _ b0.row.level ?_ ?_⟩
  · rw [x]
  rw [y]

theorem grid (openP : Stable P) (good : ∀ p ∈ S, s.Good p)
    (per : ∀ p ∈ S, s.Period p (m p)) (h : s.Supply S m t) (bad : Finset ℚ) :
    Grid n (fun a b c d => P a b c d ∧ Checks S t a b c d ∧
      More S t a b c d ∧ Free bad a c) := by
  obtain ⟨a,b,c,d,w,x,y⟩ := s.point per h
  have st := meet openP (Checks.stable S t (fun p hp => (good p hp).prime))
  have g := grid_free_of w s.nz st ⟨x,y⟩ bad
  intro I
  obtain ⟨i,hi,ni,f⟩ := g I
  refine ⟨i,hi,ni,?_⟩
  intro J
  obtain ⟨j,hj,nj,A,B,C,D,r,⟨⟨p,q⟩,e⟩,z,v,u⟩ := f J
  refine ⟨j,hj,nj,A,B,C,D,r,⟨p,q,?_,e⟩,z,v,u⟩
  intro l hl
  obtain ⟨a1,b1,c1⟩ := q l hl
  have lp := (good l hl).prime
  have cp := (good l hl).three
  exact ⟨a1.lift lp cp,b1.lift lp cp,c1.lift lp cp⟩

#print axioms point
#print axioms grid
end Seed

end ThreeCubesResearch.PellGrid
