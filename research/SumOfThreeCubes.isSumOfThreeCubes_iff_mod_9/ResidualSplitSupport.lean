import RamifiedResidualCofactors

/-! When a primitive quadratic factor is a cube, its parametrization forces
both original coordinates to be simultaneously zero or both nonzero modulo 7.
This constrains which pairs at 114 can have only inert prime divisors in
their cube-free residual. -/

namespace ThreeCubesResearch.ResidualSplitSupport
open CubeFreeResidual InertResidualFactors EisensteinCube

def HasSplit (m : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p%3=1 ∧ p∣m

theorem coprime_norm {m : ℕ} (inert : ¬HasSplit m) {a b : ℤ} (cop : IsCoprime a b)
    (at3 : IsCoprime 3 (Q a b)) : IsCoprime (m:ℤ) (Q a b) := by
  by_contra bad
  have ne : Int.gcd m (Q a b)≠1 := fun h => bad (Int.isCoprime_iff_gcd_eq_one.mpr h)
  obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd ne
  have dd : (p:ℤ)∣((Int.gcd m (Q a b)):ℤ) := by exact_mod_cast pd
  have dm : (p:ℤ)∣m := dvd_trans dd (Int.gcd_dvd_left _ _)
  have dq : (p:ℤ)∣Q a b := dvd_trans dd (Int.gcd_dvd_right _ _)
  by_cases h : p%3=1
  · exact inert ⟨p,pp,h,by exact_mod_cast dm⟩
  by_cases h2 : p%3=2
  · exact (Nat.prime_iff_prime_int.mp pp).coprime_iff_not_dvd.mp (inert_coprime pp h2 cop) dq
  have dv : 3∣p := Nat.dvd_of_mod_eq_zero (by omega)
  have pe : 3=p := ((Nat.dvd_prime pp).mp dv).resolve_left (by decide)
  subst p; exact Int.prime_three.coprime_iff_not_dvd.mp at3 dq

theorem seven_together {n x y z u : ℤ} {m : ℕ} (hn : n≡3 [ZMOD 9] ∨ n≡6 [ZMOD 9])
    (free : CubeFree m) (inert : ¬HasSplit m) (rep : x^3+y^3+z^3=n)
    (thue : z^3+(m:ℤ)*u^3=n) : (7:ℤ)∣x ↔ (7:ℤ)∣y := by
  obtain ⟨xx,yy,uu,mm,_⟩ := RamifiedResidualCofactors.residues hn rep thue
  have E : x^3+y^3=(m:ℤ)*u^3 := by linear_combination rep-thue
  obtain ⟨g,a,b,v,gx,gy,_,cop,am,bm,um,eq⟩ := InertResidual114.primitive free xx yy uu E
  obtain ⟨ab3,sum3,norm3⟩ := InertResidualDescent.three_units am bm um mm eq
  have nz : (m:ℤ)≠0 := fun h => mm (h ▸ dvd_zero _)
  obtain ⟨_,w,_,norm,_⟩ := split_coprime_coefficient nz (coprime_norm inert cop norm3) cop sum3 eq
  obtain ⟨r,s,ha,hb⟩ := parametrized cop norm3 ab3 am norm
  let F (r s : ZMod 7) := r^3-3*r^2*s+s^3
  let G (r s : ZMod 7) := r^3-3*r*s^2+s^3
  have check : ∀ g r s : ZMod 7, g*F r s=0 ↔ g*G r s=0 := by decide +kernel
  have ea : x=g*(r^3-3*r^2*s+s^3) := by rw [gx,ha];unfold realCube imagCube;ring
  have eb : y=g*(r^3-3*r*s^2+s^3) := by rw [gy,hb];unfold realCube;ring
  have A : (x:ZMod 7)=(g:ZMod 7)*F r s := by dsimp [F]; exact_mod_cast congrArg (fun t:ℤ=>(t:ZMod 7)) ea
  have B : (y:ZMod 7)=(g:ZMod 7)*G r s := by dsimp [G]; exact_mod_cast congrArg (fun t:ℤ=>(t:ZMod 7)) eb
  have H : (x:ZMod 7)=0 ↔ (y:ZMod 7)=0 := by rw [A,B]; exact check _ _ _
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd x 7).symm.trans (H.trans (ZMod.intCast_zmod_eq_zero_iff_dvd y 7))

theorem seven_at_114 {x y z u : ℤ} {m : ℕ} (free : CubeFree m) (inert : ¬HasSplit m)
    (rep : x^3+y^3+z^3=114) (thue : z^3+(m:ℤ)*u^3=114) :
    (7:ℤ)∣z ∧ (m%7=2 ∨ m%7=5) := by
  have eqn : (x:ZMod 7)^3+y^3+z^3=114 := by exact_mod_cast congrArg (fun v:ℤ=>(v:ZMod 7)) rep
  have E : (z:ZMod 7)^3+(m:ZMod 7)*(u:ZMod 7)^3=114 := by exact_mod_cast congrArg (fun v:ℤ=>(v:ZMod 7)) thue
  have same := seven_together (Or.inr (by decide)) free inert rep thue
  have same' := (ZMod.intCast_zmod_eq_zero_iff_dvd x 7).trans (same.trans (ZMod.intCast_zmod_eq_zero_iff_dvd y 7).symm)
  have tbl : ∀ x y z : ZMod 7, x^3+y^3+z^3=114 → (x=0 ↔ y=0) → z=0 := by decide +kernel
  have zz := tbl _ _ _ eqn same'
  have tbl' : ∀ m u : ZMod 7, m*u^3=114 → m=2 ∨ m=5 := by decide +kernel
  rw [zz,zero_pow (by decide : 3≠0),zero_add] at E
  refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zz,?_⟩
  rcases tbl' _ _ E with h|h
  · exact Or.inl (by simpa [ZMod.val_natCast,show (2:ZMod 7).val=2 by decide] using congrArg ZMod.val h)
  · exact Or.inr (by simpa [ZMod.val_natCast,show (5:ZMod 7).val=5 by decide] using congrArg ZMod.val h)

private theorem no106 : ¬HasSplit 106 := by
  rintro ⟨p,pp,pm,dv⟩
  have h : p∣2*53 := dv
  rcases pp.dvd_mul.mp h with d|d
  · have := ((Nat.dvd_prime Nat.prime_two).mp d).resolve_left pp.ne_one; omega
  · have := ((Nat.dvd_prime (by decide : Nat.Prime 53)).mp d).resolve_left pp.ne_one; omega

private theorem no209 : ∀ z u : ZMod 361, z^3+209*u^3≠114 := by decide +kernel

private theorem candidates : (List.range 362).all (fun m =>
    [83,106,191,209].contains m || !JoinedResidualSieve.possible m)=true := by decide +kernel

set_option maxRecDepth 10000 in
private theorem prime191 : Nat.Prime 191 := by decide +kernel

theorem cofactor_ge_362 {x y z u : ℤ} {m : ℕ} (free : CubeFree m)
    (rep : x^3+y^3+z^3=114) (thue : z^3+(m:ℤ)*u^3=114) : 362≤m := by
  by_contra! small
  have hit := List.all_eq_true.mp candidates m (List.mem_range.mpr small)
  simp [JoinedResidualSieve.necessary rep thue] at hit
  rcases hit with h|h|h|h <;> subst m
  · exact InertResidual114.no_inert_prime_power free rep thue (p:=83) (e:=1) (by decide) (by decide) (by decide)
  · have H := (seven_at_114 free no106 rep thue).2; omega
  · exact InertResidual114.no_inert_prime_power free rep thue (p:=191) (e:=1) prime191 (by decide) (by decide)
  · apply no209 z u; exact_mod_cast congrArg (fun v:ℤ=>(v:ZMod 361)) thue

end ThreeCubesResearch.ResidualSplitSupport
