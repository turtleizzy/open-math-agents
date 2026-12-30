import Dec30NXCommonPerp

/-! Local models at primes dividing exactly one coefficient. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Eis}
variable {n : ℤ} {p k : ℕ} [hp : Fact p.Prime]

theorem at_factor (q : 4<p) (u : IsCoprime n (p:ℤ)) (w : k≠0) (z : At p n)
    (j : ι) (a : (p:ℤ)∣(U j).norm) (v : IsCoprime (U j).im (p:ℤ))
    (b : ∀ i, i≠j → IsCoprime (U i).norm (p:ℤ)) :
    Model n ((p:ℤ)^k) U (fun i => (U i).norm) := by
  obtain ⟨c,o,t,g⟩ := local_perp q v w
  obtain ⟨Z,f,l⟩ := Sync.quotient ((except_unit j b).pow_right (n:=k)) g.pow_right
  obtain ⟨x,e⟩ := z
  have nz : x≠0 := by
    intro h
    exact cast_of_prime u (by rw [←e,h];simp)
  have m := dvd_pow_self (p:ℤ) w
  have k₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr a
  have o₀ : ((whole U*Z).norm:ZMod p)=0 := by rw [norm_component p U Z j,k₀,zero_mul]
  have i : (1:ℤ) ≡ mark (whole U*Z) [ZMOD (p:ℤ)^k] := by
    rw [←unpack U j,mul_assoc]
    exact o.trans (f.symm.mul_left _).mark'
  refine regular (goal:=fun i => (U i).norm) q u w (restrict l (dvd_refl _) m) i nz (by rw [o₀,sub_zero,e]) ?_
  intro y
  have p₃ := (Step.units q).2
  by_cases h : y=j
  · subst y
    have d := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (f.norm.of_dvd m)
    rw [norm_perp] at d
    push_cast at d
    refine ⟨2*3*(c:ZMod p),mul_ne_zero (mul_ne_zero (gt_two q) p₃) (cast_of_prime t),?_⟩
    rw [d,k₀]
    ring
  have d := cast_of_prime (b y h)
  have e' : ((others U y*Z).norm:ZMod p)=0 := by
    rw [norm_component p U Z y] at o₀
    exact (mul_eq_zero.mp o₀).resolve_left d
  obtain ⟨s,r⟩ := split_root v a
  have i' : s≠0 := by
    intro h'
    rw [h'] at r
    exact p₃ (by linear_combination r)
  exact ⟨s*(U y).norm,mul_ne_zero i' d,by rw [e',mul_pow,r];ring⟩

#print axioms at_factor

end Common

end ThreeCubesResearch.NX
