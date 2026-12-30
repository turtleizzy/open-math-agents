import Dec30CubeDetectCost

/-! Simultaneous prime selection for a noncube, an arithmetic progression and any sequence of at most exponential size. -/
namespace ThreeCubesResearch.CubeDetect

open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {A B D : ℕ → Prop} {s w u : ℝ}

open Sieve
variable {L p q : ℕ} {m : ℤ} {S : Finset ℕ}

variable {R C B K : ℕ} {E : ℕ → ℕ → Prop} {J : ℝ}

theorem long (u : 0< L) (i : 3 ∣ L) (v : Noncube m) (r : Rare E J) (C B : ℕ) :
    ∃ p : ℕ, Detect L m p ∧ B< p ∧ ¬Covered E C p := by
  by_contra! t
  have a : (0:ℝ)< L.totient := by exact_mod_cast Nat.totient_pos.mpr u
  have j := Real.log_pos (by norm_num : (1:ℝ)<2)
  let η := Real.log 2/(3*L.totient)/(3*65536)
  obtain ⟨S,K,g,k,z⟩ := tune L r.1 (by positivity : 0<192*((C:ℝ)+1))
    (show 0<η by unfold η; positivity)
  have w := cost u i v g r (C:=C) (B:=B) t k
  have l : 3*η*rho S*65536=Real.log 2/(3*L.totient)*rho S := by
    unfold η
    ring
  linarith only [w,l,z]

theorem sequence_prime (F : ℕ → ℕ) (w : 1≤ B)
    (h : ∀ j, 0< j → 0< F j ∧ F j≤ B^j) (u : 0< L) (i : 3 ∣ L)
    (v : Noncube m) (C D : ℕ) :
    ∃ p : ℕ, Nat.Prime p ∧ D< p ∧ (p:ZMod L)=1 ∧
      (∀ j : ℕ, j ∣ p-1 → p ∣ F j → C^2*p < j^2) ∧
      ∀ y : ZMod p, y^3≠m := by
  obtain ⟨p,⟨a,b,e⟩,d,g⟩ := long u i v (seq_rare F w h) C D
  have z : 1≡p [MOD L] := (Nat.modEq_iff_dvd' a.one_le).mpr b
  exact ⟨p,a,d,by simpa using (ZMod.natCast_eq_natCast_iff p 1 L).mpr z.symm,
    fun j y x => lt_of_not_ge fun f => g ⟨j,y,f,x⟩,e⟩

#print axioms long
#print axioms sequence_prime
end

end ThreeCubesResearch.CubeDetect
