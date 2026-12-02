import CubicGapExceptionalHessianDirection

/-! A single auxiliary local condition forces a nonsquare Hessian and a
split node quadratic while avoiding every preassigned direction polynomial. -/
namespace ThreeCubesResearch.CubicGapExceptionalAuxiliaryWindow
open Polynomial CubicGapExceptionalHessianDirection

theorem exists_residue (A B C k M : ℤ) (avoid : ℤ[X]) (N : ℕ)
    (disc : B^2-4*A*C≠0) (kn : k≠0) (mn : M≠0) (nz : avoid≠0) :
    ∃ p : ℕ, p.Prime ∧ N<p ∧ ¬(p:ℤ)∣M ∧ (2:ZMod p)≠0 ∧
      ∃ u z : ZMod p, u≠0 ∧ (k:ZMod p)=u^2 ∧
        ¬IsSquare ((A:ZMod p)*z^2+B*z+C) ∧ avoid.eval₂ (Int.castRingHom (ZMod p)) z≠0 := by
  let D := B^2-4*A*C
  let H := max N (1+2*(avoid.natDegree+1))
  let V := M*k*D*avoid.leadingCoeff*(H.factorial:ℤ)
  have vn : V≠0 := by
    apply mul_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero H)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero mn kn) disc) (leadingCoeff_ne_zero.mpr nz)
  obtain ⟨p,pp,away,ks,ds,two⟩ := CubicGapExceptionalSplitAuxiliary.split k D V disc vn
  letI : Fact p.Prime := ⟨pp⟩
  have cast : (V:ZMod p)≠0 := fun h => away ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have parts : (M:ZMod p)≠0 ∧ (k:ZMod p)≠0 ∧ (D:ZMod p)≠0 ∧ (avoid.leadingCoeff:ZMod p)≠0 ∧ (H.factorial:ZMod p)≠0 := by
    dsimp [V] at cast; push_cast at cast; simp only [ne_eq,mul_eq_zero,not_or] at cast; tauto
  have high : H<p := by
    by_contra! le
    exact parts.2.2.2.2 ((ZMod.natCast_eq_zero_iff ..).mpr (Nat.dvd_factorial pp.pos le))
  let F := avoid.map (Int.castRingHom (ZMod p))
  have fn : F≠0 := by
    intro h
    apply parts.2.2.2.1
    have coeff := congrArg (fun q : (ZMod p)[X] => q.coeff avoid.natDegree) h
    change (Int.castRingHom (ZMod p)) (avoid.coeff avoid.natDegree)=0
    simpa only [F,coeff_map,coeff_zero] using coeff
  obtain ⟨u,hu⟩ := ks
  obtain ⟨w,hw⟩ := ds
  have un : u≠0 := by rintro rfl; simp_all
  have wn : w≠0 := by rintro rfl; simp_all
  have sc : (B:ZMod p)^2-4*A*C=w^2 := by simpa [D,pow_two] using hw
  have odd : ringChar (ZMod p)≠2 := by
    rw [ZMod.ringChar_zmod_n]
    intro h; subst p; exact two (by decide)
  have bound : 1+2*(F.natDegree+1)<Fintype.card (ZMod p) := by
    rw [ZMod.card]
    have dl : F.natDegree≤avoid.natDegree := natDegree_map_le
    omega
  obtain ⟨z,ns,nf⟩ := avoiding_polynomial (A:ZMod p) B C w F fn two odd wn sc bound
  exact ⟨p,pp,(le_max_left ..).trans_lt high,fun div => parts.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr div),
    two,u,z,un,by simpa [pow_two] using hu,ns,by simpa only [F,eval_map] using nf⟩

#print axioms exists_residue
end ThreeCubesResearch.CubicGapExceptionalAuxiliaryWindow
