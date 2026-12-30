import Dec30NXCommonEligible

/-! Shared split prime factors cause no obstruction after duplicating every index. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Eis}
variable {n : ℤ} {p k : ℕ} [hp : Fact p.Prime]

theorem saturated (c : Clean n (whole U)) (w : k≠0)
    (d : (p:ℤ)∣(whole U).norm) (f : ∀ i, (p:ℤ)∣(others U i).norm) :
    Model n ((p:ℤ)^k) U (fun _ => 1) := by
  obtain ⟨a,_⟩ := c.2 p hp.out d
  obtain ⟨x,e⟩ := a.2.2.2
  have nz : x≠0 := by
    intro h
    exact cast_of_prime a.2.2.1 (by rw [←e,h];simp)
  have b := c.primitive d
  obtain ⟨u,l,_,v⟩ := local_perp a.gt b w
  obtain ⟨s,r⟩ := split_root b d
  have i : s≠0 := by
    intro h
    rw [h] at r
    exact (Step.units a.gt).2 (by linear_combination r)
  refine regular (goal:=fun _ => 1) a.gt a.2.2.1 w v l nz ?_ (fun j => ⟨s,i,?_⟩)
  · rw [map_mul,Int.cast_mul,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d,zero_mul,sub_zero,e]
  rw [map_mul,Int.cast_mul,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (f j),zero_mul,r]
  push_cast
  ring

#print axioms saturated

end Common

end ThreeCubesResearch.NX
