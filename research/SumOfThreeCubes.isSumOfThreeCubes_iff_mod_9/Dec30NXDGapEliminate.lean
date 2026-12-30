import Dec30NXDGapSquare

/-! Every local pair sum has a prime factor outside the prescribed obstruction set, except one. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace DGap

variable {h n : ℤ}

theorem squares (r : ℤ) : r^2%3≠2 ∧ r^2%4≠3 := by
  have a : ∀ x : ZMod 3, x^2 ≠ 2 := by decide
  have b : ∀ x : ZMod 4, x^2 ≠ 3 := by decide
  constructor
  · intro h
    have j := (ZMod.intCast_eq_intCast_iff (r^2) 2 3).mpr (by unfold Int.ModEq;omega)
    push_cast at j
    exact a _ j
  intro h
  have j := (ZMod.intCast_eq_intCast_iff (r^2) 3 4).mpr (by unfold Int.ModEq;omega)
  push_cast at j
  exact b _ j

theorem Local.unique (s : Local n h) (c : n%9=6) (d : n%8=2)
    (b : ∀ p : ℕ, p.Prime → 3<p → (p:ℤ)∣h → Stops n p) : h=1 := by
  have u := s.three c
  have v (p : ℕ) (hp : p.Prime) (d2 : p≠2) (e : (p:ℤ)∣h) :
      (p:ℤ)^2∣h ∧ ¬(p:ℤ)^3∣h ∧ ¬∃ r : ℤ, h=r^2 := by
    have d3 : p≠3 := by intro f;subst p;omega
    have m : 3<p := by have := hp.two_le;omega
    exact s.factor (b p hp m e) (Nat.prime_iff_prime_int.mp hp)
      (fun w => d3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by exact_mod_cast w))) e
  by_cases i : 2∣h
  · have k := s.two d i
    obtain ⟨t,rfl⟩ := i
    have g : Double t := by
      intro p hp ep
      have d2 : p≠2 := by intro f;subst p;omega
      have y : ¬(p:ℤ)∣2 := fun z =>
        d2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast z))
      obtain ⟨a,j,_⟩ := v p hp d2 (dvd_mul_of_dvd_right ep _)
      have cop := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr y
      exact ⟨cop.pow_left.dvd_of_dvd_mul_left a,fun z => j (dvd_mul_of_dvd_right z _)⟩
    obtain ⟨r,e⟩ := g.shape (by omega)
    have := squares r
    omega
  have g : Double h := by
    intro p hp ep
    obtain ⟨a,j,_⟩ := v p hp (by intro f;subst p;omega) ep
    exact ⟨a,j⟩
  obtain ⟨r,e⟩ := g.shape (by omega)
  have f : h=r^2 := by have := squares r;omega
  by_cases j : h.natAbs=1
  · omega
  obtain ⟨p,hp,a⟩ := Nat.exists_prime_and_dvd j
  have k : (p:ℤ)∣h := Int.natAbs_dvd_natAbs.mp (by simpa using a)
  exact ((v p hp (by intro l;subst p;omega) k).2.2 ⟨r,f⟩).elim

#print axioms Local.unique

end DGap

end ThreeCubesResearch.NX
