import Dec30NXQTame

/-! When three divides the rational input exactly once, its ramified character vanishes. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual CubicJacobi CubicLocal CubicFrobenius QuadraticAlgebra

set_option maxHeartbeats 2000000

namespace Tangent

variable {n : ℤ} {C : Eis}

theorem Good.wild (g : Good n C) (h : 3∣n) (j : ¬9∣n) : 9∣C.im := by
  obtain ⟨m,o⟩ := h
  have z : m.natAbs≠0 := by omega
  let l := m.natAbs.primeFactorsList
  have hl : (l.prod:ℤ)=m ∨ (l.prod:ℤ)= -m := by
    unfold l
    rw [Nat.prod_primeFactorsList z]
    rcases Int.natAbs_eq m with h|h <;> omega
  have p : ∀ q∈(3::l), Nat.Prime q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl|e
    · exact Nat.prime_three
    exact Nat.prime_of_mem_primeFactorsList e
  have e : ((3::l).prod:ℤ)=n ∨ ((3::l).prod:ℤ)= -n := by
    rw [List.prod_cons,Nat.cast_mul]
    rw [show ((3:ℕ):ℤ)=3 by norm_num]
    omega
  have i : 3∣C.im := g.real 3 Nat.prime_three (by omega)
  obtain ⟨r,k⟩ := g.list p e
  obtain ⟨f,hf,v⟩ := g.balance p e (D:=C) rfl i
  have a : (l.map f).prod=1 := by
    apply List.prod_eq_one
    intro u hu
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
    have lq := List.mem_cons_of_mem 3 hq
    have t : q≠3 := by
      intro eq
      have d : (q:ℤ)∣(l.prod:ℤ) := Int.ofNat_dvd.mpr (List.dvd_prod hq)
      subst q
      rw [show ((3:ℕ):ℤ)=3 by norm_num] at d
      omega
    obtain ⟨pp,nc⟩ := r q lq
    have b : (q:ℤ)∣(C*C).im := by
      obtain ⟨s,w⟩ := k q lq
      rw [im_mul,w]
      exact ⟨2*s*C.re-q*s^2,by ring⟩
    exact CubicLocal.trivial pp nc (fun h => (t h).elim) (fun _ => b) (hf q lq)
  rw [List.map_cons,List.prod_cons,a,mul_one] at v
  have u : RamifiedSymbol.Ramified C 1 := by simpa [Value,v] using hf 3 (by simp)
  have y := Int.modEq_iff_dvd.mp u.2
  simpa using y

#print axioms Good.wild
end Tangent

end ThreeCubesResearch.NX
