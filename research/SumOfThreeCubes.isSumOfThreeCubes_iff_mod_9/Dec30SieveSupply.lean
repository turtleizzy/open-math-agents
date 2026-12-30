import Dec30SieveCompare
import Dec30SieveTune

/-! Primes in the class one avoiding all short exceptional divisors of the shift. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

variable {S T U : Finset ℕ}

variable {L M : ℕ}

variable {C K B : ℕ} {J : ℝ} {E : ℕ → ℕ → Prop}

theorem free_prime (u : 0< L) (r : Rare E J) (C B : ℕ) :
    ∃ p : ℕ, Nat.Prime p ∧ B< p ∧ (p:ZMod L)=1 ∧ ¬ Covered E C p := by
  by_contra! t
  have v : (0:ℝ)< L.totient := by exact_mod_cast Nat.totient_pos.mpr u
  let η := (1:ℝ)/(2*L.totient)/(3*65536)
  obtain ⟨S,K,g,k,z⟩ := tune L r.1 (by positivity : 0<192*((C:ℝ)+1))
    (show 0<η by unfold η; positivity)
  have a := density_cost (C:=C) (B:=B) u g r t k
  have w : 3*η*rho S*65536=rho S/(2*L.totient) := by
    unfold η
    ring
  linarith only [a,w,z]

theorem long_divisors (u : 0< L) (r : Rare E J) (C B : ℕ) :
    ∃ p : ℕ, Nat.Prime p ∧ B< p ∧ (p:ZMod L)=1 ∧
      ∀ j : ℕ, j ∣ p-1 → E p j → C^2*p < j^2 := by
  obtain ⟨p,h,l,i,v⟩ := free_prime u r C B
  exact ⟨p,h,l,i,fun j d w => lt_of_not_ge (fun e => v ⟨j,d,e,w⟩)⟩

#print axioms free_prime
#print axioms long_divisors

end

end ThreeCubesResearch.Sieve
