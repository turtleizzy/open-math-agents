import Dec27BinaryBranches
import Mathlib.Data.ZMod.Units

/-! At each prime ≥ 5 dividing the level, regular orderings lift at all powers. -/
namespace ThreeCubesResearch.BinaryFamily.Rotate

variable {p : ℕ} [Fact p.Prime]

theorem unit_power (l : ℕ) {x : ℤ} (h : (x:ZMod p)≠0) :
    IsUnit (x:ZMod (p^l)) := by
  have hc := (ZMod.coe_int_isUnit_iff_isCoprime x p).mp (isUnit_iff_ne_zero.mpr h)
  rw [ZMod.coe_int_isUnit_iff_isCoprime,Nat.cast_pow]
  exact hc.pow_left

private theorem exceptional (U z : ZMod 7) (h : z≠0) : 32*z^3-U^3≠0 := by
  revert U z
  decide +kernel

private theorem small {p m : ℕ} (h : 0 < m) (hm : m < p) : (m:ZMod p)≠0 := by
  exact (ZMod.natCast_eq_zero_iff m p).not.mpr (Nat.not_dvd_of_pos_of_lt h hm)

theorem alternative (hp : 5 ≤ p) (U z : ZMod p) (hz : z≠0) :
    32*z^3-U^3≠0 ∨ 4*z^3-8*U^3≠0 := by
  by_cases h : p=7
  · subst p
    exact Or.inl (exceptional U z hz)
  have h7 : (7:ZMod p)≠0 := by
    have hnd := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime)
      (by norm_num : Nat.Prime 7)).not.mpr h
    exact_mod_cast (ZMod.natCast_eq_zero_iff 7 p).not.mpr hnd
  have h2 : (2:ZMod p)≠0 := by exact_mod_cast small (m:=2) (p:=p) (by decide) (by omega)
  have h3 : (3:ZMod p)≠0 := by exact_mod_cast small (m:=3) (p:=p) (by decide) (by omega)
  by_contra hh
  have hf := not_or.mp hh
  simp only [ne_eq,not_not] at hf
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2)
    (pow_ne_zero 2 h3)) h7) (pow_ne_zero 3 hz)) (by linear_combination 8*hf.1-hf.2)

theorem move_square {R : Type*} [CommRing R] {h U z w : R}
    (hh : IsNilpotent h) (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R))
    (hU : IsUnit U) (hw : IsUnit w) (he : h ∣ U^3+4*z^3+3*U*w^2) :
    ∃ W, IsUnit W ∧ U^3+4*z^3+3*U*W^2=0 := by
  obtain ⟨v,hv⟩ := (h3.mul hU).dvd (a:= -(U^3+4*z^3))
  have hq : Lift.reduce h v=Lift.reduce h (w^2) := by
    rw [Lift.reduce,Ideal.Quotient.eq,Ideal.mem_span_singleton]
    apply (h3.mul hU).dvd_mul_left.mp
    convert dvd_neg.mpr he using 1
    linear_combination -hv
  obtain ⟨W,hW⟩ := Lift.lift_square hh h2 hq hw
  have hu := Lift.unit_of_eq hh hq (hw.pow 2)
  rw [hW] at hu
  refine ⟨W,(IsUnit.mul_iff.mp hu).1,?_⟩
  rw [sq,← hW,← hv,add_neg_cancel]

theorem prime_power_of_dvd (hp : 5 ≤ p) (l : ℕ) {n U z w : ℤ} (hn : (p:ℤ) ∣ n)
    (hU : (U:ZMod p)≠0) (hz : (z:ZMod p)≠0) (hw : (w:ZMod p)≠0)
    (hd : (p:ZMod (p^l)) ∣ (U:ZMod (p^l))^3+4*z^3+3*U*w^2) :
    Ready (n:ZMod (p^l)) U z := by
  have hnil : IsNilpotent (n:ZMod (p^l)) := by
    refine ⟨l,?_⟩
    rw [←Int.cast_pow,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow]
    exact pow_dvd_pow_of_dvd hn l
  have h2 : IsUnit (2:ZMod (p^l)) := by
    have h : ((2:ℤ):ZMod p)≠0 := by
      exact_mod_cast small (m:=2) (p:=p) (by decide) (by omega)
    simpa using unit_power l h
  have h3 : IsUnit (3:ZMod (p^l)) := by
    have h : ((3:ℤ):ZMod p)≠0 := by
      exact_mod_cast small (m:=3) (p:=p) (by decide) (by omega)
    simpa using unit_power l h
  have hpn : IsNilpotent (p:ZMod (p^l)) := by
    refine ⟨l,?_⟩
    rw [←Nat.cast_pow,ZMod.natCast_eq_zero_iff]
  obtain ⟨W,hW,eq⟩ := move_square hpn h2 h3 (unit_power l hU) (unit_power l hw) hd
  have hD : (n:ZMod (p^l)) ∣ (U:ZMod (p^l))^3+4*z^3+3*U*W^2 := by
    rw [eq]
    exact dvd_zero _
  rcases alternative hp U z hz with h|h
  · refine left_branch hnil h2 h3 (unit_power l hU) (unit_power l hz) hW hD ?_
    have hu := unit_power l (x:=32*z^3-U^3) (p:=p) (by push_cast; exact h)
    push_cast at hu
    exact hu
  · refine right_branch hnil h2 h3 (unit_power l hU) (unit_power l hz) hW hD ?_
    have hu := unit_power l (x:=4*z^3-8*U^3) (p:=p) (by push_cast; exact h)
    push_cast at hu
    exact hu

theorem prime_power (hp : 5 ≤ p) (l : ℕ) {n U z w : ℤ} (hn : (p:ℤ) ∣ n)
    (hU : (U:ZMod p)≠0) (hz : (z:ZMod p)≠0) (hw : (w:ZMod p)≠0)
    (he : (U:ZMod (p^l))^3+4*z^3+3*U*w^2=4*n) :
    Ready (n:ZMod (p^l)) U z := by
  apply prime_power_of_dvd hp l hn hU hz hw
  rw [he]
  obtain ⟨c,hc⟩ := hn
  refine ⟨4*c,?_⟩
  rw [hc]
  push_cast
  ring

theorem exists_prime_power (hp : 5 ≤ p) (l : ℕ) {n : ℤ} (hn : (p:ℤ) ∣ n) :
    Ready (n:ZMod (p^l)) 1 (-1) := by
  have h := prime_power_of_dvd hp l hn (U:=1) (z:=-1) (w:=1)
    (by norm_num) (by norm_num) (by norm_num)
    (by convert (dvd_zero (p:ZMod (p^l))) using 1; push_cast; ring)
  simpa using h

theorem prime_residue (hp : 5 ≤ p) (l : ℕ) {n U z w : ℤ} (hn : (p:ℤ) ∣ n)
    (hU : (U:ZMod p)≠0) (hz : (z:ZMod p)≠0) (hw : (w:ZMod p)≠0)
    (he : (U:ZMod p)^3+4*z^3+3*U*w^2=0) :
    Ready (n:ZMod (p^l)) U z := by
  apply prime_power_of_dvd hp l hn hU hz hw
  have hd : (p:ℤ) ∣ U^3+4*z^3+3*U*w^2 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by push_cast; exact he)
  obtain ⟨c,hc⟩ := hd
  have eq := congrArg (Int.cast (R:=ZMod (p^l))) hc
  push_cast at eq
  exact ⟨c,eq⟩

#print axioms prime_residue
#print axioms prime_power
#print axioms exists_prime_power

end ThreeCubesResearch.BinaryFamily.Rotate
