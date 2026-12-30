import Dec30MonitorUniversal

/-! At a prime congruent to one modulo three, multiplying by a noncube cycles the three residue classes. -/
namespace ThreeCubesResearch.AP

open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {A B D : ℕ → Prop} {s w u : ℝ}

open Sieve CubeDetect
variable {L p q : ℕ} {m : ℤ} {S : Finset ℕ}

variable {u' : ℤ} {T : List ℤ}

def Local (p : ℕ) (x : ZMod p) : Prop := ∃ y : ZMod p, y^3=x

theorem power [h : Fact p.Prime] {g : ZMod p} (n : g≠0) (z : IsPrimitiveRoot g (p-1))
    (a : 3 ∣ p-1) (k : ℕ) : Local p (g^k) ↔ 3 ∣ k := by
  constructor
  · rintro ⟨x,e⟩
    have b : x≠0 := fun i => pow_ne_zero k n (by rw [←e,i]; simp)
    obtain ⟨d,s⟩ := a
    have l := h.out.one_lt
    have dp : 0< d := by omega
    have j : g^(k*d)=1 := by
      rw [pow_mul,←e,←pow_mul,←s,ZMod.pow_card_sub_one_eq_one b]
    have y := z.dvd_of_pow_eq_one _ j
    rw [s] at y
    exact (Nat.mul_dvd_mul_iff_right dp).mp y
  rintro ⟨j,rfl⟩
  exact ⟨g^j,by rw [←pow_mul,mul_comm]⟩

theorem residue [h : Fact p.Prime] (a : 3 ∣ p-1) {x y : ZMod p}
    (nx : x≠0) (ny : y≠0) :
    ∃ i j : ℕ, (Local p x ↔ 3 ∣ i) ∧ (Local p y ↔ 3 ∣ j) ∧
      (Local p (x*y) ↔ 3 ∣ i+j) ∧ (Local p (x*y^2) ↔ 3 ∣ i+2*j) := by
  let : NeZero (p-1) := ⟨Nat.sub_ne_zero_of_lt h.out.one_lt⟩
  obtain ⟨g,v⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at v
  have l : IsPrimitiveRoot (g:ZMod p) (p-1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (v ▸ IsPrimitiveRoot.orderOf g)
  obtain ⟨i,_,rfl⟩ := l.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nx)
  obtain ⟨j,_,rfl⟩ := l.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ny)
  have t := power g.ne_zero l a
  refine ⟨i,j,t i,t j,?_,?_⟩
  · rw [←pow_add,t]
  rw [←pow_mul,←pow_add,t,mul_comm j 2]

#print axioms residue
end

end ThreeCubesResearch.AP
