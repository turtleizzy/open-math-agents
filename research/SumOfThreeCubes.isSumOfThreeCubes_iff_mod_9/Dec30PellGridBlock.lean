import Dec30PellGridLevel
import Dec30PellGridPaint

/-! An explicit sufficient test on a finite set of split primes, subject to a two-binomial counting lemma. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

def Range (p e : ℕ) : Prop := 3 ∣ e ∧ 0< e ∧ 1000000000000 * e^2 < p ∧ e ∣ p-1

namespace Seed
variable (s : Seed n P) (S : Finset ℕ)

def Selected (p : ℕ) : Prop :=
  s.Good p ∧ (n:ZMod p)≠0 ∧ (s.u:ZMod p)≠0 ∧
  ∃ (r : ZMod p) (l e : ℕ), r^2=(discr s.u s.v:ZMod p) ∧ Nat.Prime l ∧
    e*l=p-1 ∧ Range p e ∧ ((s.U:ZMod p)+r*s.V)^e≠1 ∧
    ∀ q ∈ S, q≠p → ¬ l ∣ q-1

theorem selected (pc : ∀ p e : ℕ, Nat.Prime p → Range p e → Paint p e)
    (op : Stable P) (h : ∀ p ∈ S, s.Selected S p)
    (t : ℕ → ℤ) (tn : ∀ p ∈ S, (t p:ZMod p)≠0) (bad : Finset ℚ) :
    Grid n (fun a b c d => P a b c d ∧ Checks S t a b c d ∧ More S t a b c d ∧
      Free bad a c) := by
  let m : ℕ → ℕ := fun q => q-1
  have choose (p : ℕ) (hp : p ∈ S) :
      s.Period p (m p) ∧ ∃ j : ℕ, s.Hit p (t p) (other S m p*j) := by
    obtain ⟨g,nn,un,r,l,e,rr,hl,prod,a,z,k⟩ := h p hp
    let : Fact p.Prime := ⟨g.prime⟩
    obtain ⟨b⟩ := s.split g nn un rr
    have cop : Nat.Coprime l (other S m p) := by
      apply Nat.Coprime.prod_right
      intro q hq
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
      exact hl.coprime_iff_not_dvd.mpr (k q mem ne)
    exact ⟨b.full_period,b.visit (tn p hp) (pc _ _ g.prime a) a.1 hl prod z cop⟩
  exact s.grid op (fun p i => (h p i).1) (m:=m) (fun p i => (choose p i).1)
    (s.supply_of_product S m t fun p i => (choose p i).2) bad

#print axioms selected
end Seed

end ThreeCubesResearch.PellGrid
