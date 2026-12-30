import Dec30NXCommonArray

/-! An elementary supply of arbitrarily large split prime bases admitting the target cube. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {p : ℕ} [hp : Fact p.Prime] {n t : ℤ}

theorem split_from_discriminant (q : 4<p) {x : ZMod p} (e : x^2= -3) : p%3=1 := by
  let r := (x-1)/2
  have i := gt_two q
  have g : r^2+r+1=0 := by
    unfold r
    field_simp
    linear_combination e
  have u : r^3=1 := by linear_combination (r-1)*g
  have b : r≠0 := fun h => (one_ne_zero : (1:ZMod p)≠0) (by simpa [h] using g)
  by_contra j
  obtain ⟨a,l,f⟩ : ∃ a l : ℕ, 3*a=(p-1)*l+1 := by
    by_cases w : p%3=0
    · exact ⟨p/3,1,by omega⟩
    exact ⟨(2*p-1)/3,2,by omega⟩
  have h : r=1 := by
    have z : r^(3*a)=1 := by rw [pow_mul,u,one_pow]
    simpa only [f,pow_add,pow_mul,ZMod.pow_card_sub_one_eq_one b,one_pow,one_mul,pow_one] using z
  rw [h] at g
  exact (Step.units q).2 (by linear_combination g)

theorem allowed_value (q : 4<p) (i : (p:ℤ)∣1+27*n^2*t^6) : Allowed n p := by
  have v := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr i
  push_cast at v
  refine ⟨hp.out,split_from_discriminant q (x:=9*n*(t:ZMod p)^3) ?_,prime_of_cast ?_,
    -3*(n:ZMod p)*(t:ZMod p)^2,?_⟩
  · linear_combination 3*v
  · intro l
    exact (one_ne_zero : (1:ZMod p)≠0) (by simpa [l] using v)
  linear_combination -(n:ZMod p)*v

theorem arbitrarily_large (nz : n≠0) (H : ℕ) : ∃ p : ℕ, H<p ∧ Allowed n p := by
  let B := max 4 H
  let t : ℤ := B.factorial
  have u : t≠0 := by dsimp [t];exact_mod_cast (Nat.factorial_pos B).ne'
  have v : 1<1+27*n^2*t^6 := lt_add_of_pos_right _ (by positivity)
  obtain ⟨p,w,e⟩ := Nat.exists_prime_and_dvd (show (1+27*n^2*t^6).natAbs≠1 by omega)
  let : Fact p.Prime := ⟨w⟩
  have i := Int.natCast_dvd.mpr e
  have h : B<p := by
    by_contra! h
    have d : (p:ℤ)∣t := by dsimp [t];exact_mod_cast Nat.dvd_factorial w.pos h
    have g := dvd_sub i (dvd_mul_of_dvd_right (dvd_pow d (by decide : 6≠0)) (27*n^2))
    exact (Nat.prime_iff_prime_int.mp w).not_isUnit (isUnit_of_dvd_one (by simpa using g))
  exact ⟨p,(le_max_right _ _).trans_lt h,allowed_value ((le_max_left _ _).trans_lt h) i⟩

#print axioms arbitrarily_large

end Common

end ThreeCubesResearch.NX
