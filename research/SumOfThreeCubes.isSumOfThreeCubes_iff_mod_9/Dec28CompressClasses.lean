import Dec28CompressDensity

/-! The congruence closure of this explicit family of primitive integer triples. -/
namespace ThreeCubesResearch.Compress

open SumOfThreeCubes

def AllClasses (n : ℤ) : Prop :=
  ∀ M : ℕ, 0<M → ∀ H : ℤ, ∃ a b j : ℤ, H<a ∧ H<b ∧ H<j ∧ Family n M a b j

theorem allClasses_iff (n : ℤ) :
    AllClasses n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  constructor
  · intro h
    apply (LocalSolutions.finite_iff n).mp
    intro M hm
    obtain ⟨a,b,j,_,_,_,r⟩ := h M (by omega) 0
    obtain ⟨m,e,x,y,z,u⟩ := r.represented
    refine ⟨x,y,z,?_⟩
    rw [←(ZMod.intCast_eq_intCast_iff m n M).mpr e,u]
    simp
  intro h M hm H
  obtain ⟨a,b,j,ha,hb,r⟩ := family h M hm H
  obtain ⟨s,e,hs⟩ := ResidualTransfer.large_lift j ((108*(M:ℤ))^4) H (by positivity)
  obtain ⟨k,hk⟩ := e.symm.dvd
  have eq : s=j+(108*M)^4*k := by omega
  exact ⟨a,b,s,ha,hb,hs,eq.symm ▸ r k⟩

#print axioms allClasses_iff

end ThreeCubesResearch.Compress
