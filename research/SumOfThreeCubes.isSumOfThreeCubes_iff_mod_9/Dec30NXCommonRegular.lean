import Dec30NXCommonGlobal

/-! At ordinary primes only one norm coordinate and one discriminant per coefficient are needed. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Eis}
variable {n : ℤ} {p k : ℕ} [hp : Fact p.Prime] {Z : Eis}

theorem gt_two (q : 4<p) : (2:ZMod p)≠0 := by
  have i : ¬p∣2 := fun j => (by omega : ¬p≤2) (Nat.le_of_dvd (by decide) j)
  simpa using mt (CharP.cast_eq_zero_iff (ZMod p) p 2).mp i

theorem primitive (l : (1:ℤ) ≡ mark (whole U*Z) [ZMOD p]) (i : ι) :
    ¬EqE p 0 (others U i*Z) := by
  intro j
  have e : (0:ℤ) ≡ mark (whole U*Z) [ZMOD p] := by
    simpa [←mul_assoc,unpack,mark] using (j.mul_left (U i)).mark'
  have t := (Int.modEq_zero_iff_dvd.mp (l.trans e.symm))
  exact (Nat.prime_iff_prime_int.mp hp.out).not_isUnit (isUnit_of_dvd_one t)

theorem regular {goal : ι → ℤ} (q : 4<p) (u : IsCoprime n (p:ℤ)) (w : k≠0)
    (j : IsCoprime Z.norm (p:ℤ)) (l : (1:ℤ) ≡ mark (whole U*Z) [ZMOD (p:ℤ)^k])
    {z : ZMod p} (v : z≠0) (e : z^3=(n:ZMod p)-(whole U*Z).norm)
    (d : ∀ i, ∃ r : ZMod p, r≠0 ∧
      r^2=3*(4*((others U i*Z).norm:ZMod p)-(goal i:ZMod p)^2)) :
    Model n ((p:ℤ)^k) U goal := by
  have p3 := (Step.units q).2
  have c : IsCoprime (3:ℤ) (p:ℤ) := prime_of_cast (by simpa using p3)
  have pm := (Nat.prime_iff_prime_int.mp hp.out).ne_zero
  have m : IsCoprime z.valMinAbs (p:ℤ) := prime_of_cast (by simpa using v)
  have eq : z.valMinAbs^3 ≡ n-(whole U*Z).norm [ZMOD p] := by
    rw [←ZMod.intCast_eq_intCast_iff]
    simpa using e
  obtain ⟨s,b,a⟩ := Sync.lift eq (c.mul_left m.pow_left) k
  have t (i) : ∃ R : Eis, IsCoprime R.norm (p:ℤ) ∧
      Aim ((p:ℤ)^k) (others U i*Z) (goal i) R := by
    obtain ⟨r,h,g⟩ := d i
    exact finite_aim (gt_two q) p3 (primitive (l.of_dvd (dvd_pow_self _ w)) i) h g k
  choose R y h using t
  obtain ⟨W,f,i⟩ := Sync.quotient ((whole_unit y).pow_right (n:=k)) j.pow_right
  have o := (Sync.complete_int (pow_ne_zero k pm)).2 n (c.mul_left u).pow_right
  exact ⟨Z,W,s,R,Sync.bound_unit 2 (cop_transfer b m).pow_right,Sync.bound_unit 1 j.pow_right,
    f.symm,l,a,o _ i,fun i => (y i).pow_right,fun i => o _ (y i).pow_right,h⟩

#print axioms regular

end Common

end ThreeCubesResearch.NX
