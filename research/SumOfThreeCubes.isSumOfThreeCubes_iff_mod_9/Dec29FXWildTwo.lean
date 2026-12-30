import Dec29FXWildLast

/-! Constant quotient theorem for coefficientwise reduction to F₃[t]. -/
namespace ThreeCubesResearch.FX.WildTwo
open Polynomial
local notation "F" => ZMod 3
local notation "R" => (ZMod 3)[X]
namespace Reduction

variable {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
variable (r : Reduction K) {U D Z N A H : K} {B : R}

theorem build (cop : IsCoprime (r.f H) (r.f A)) (ne : r.f H ≠ 0)
    (na : r.f A ≠ 0) (nb : B ≠ 0) (eu : r.f U = r.f A^3*B)
    (ed : r.f D = r.f H^3*B) (ez : r.f Z = -r.f A*r.f H^2*B)
    (e : 4*(U*D^2+Z^3)+27*U^3=81*N) :
    ∃ b W u d L J : K, r.f b = B ∧
      H^3*u+2*A^3*d+A^2*H*W=3*L ∧ digit N A H b W u d L J := by
  obtain ⟨b,hb⟩ := r.onto B
  rw [←hb] at nb eu ed ez ⊢
  obtain ⟨b',u,d,W,hb',hu,hd,hz⟩ := r.second cop ne na nb eu ed ez e
  obtain ⟨L,J,l,f⟩ := r.compute_digit ne (hb'.symm ▸ nb) hu hd hz e
  exact ⟨b',W,u,d,L,J,hb',l,f⟩

theorem normalized (cop : IsCoprime (r.f H) (r.f A)) (ne : r.f H ≠ 0)
    (na : r.f A ≠ 0) (eu : r.f U = r.f A^3)
    (ed : r.f D = r.f H^3) (ez : r.f Z = -r.f A*r.f H^2)
    {n : F} (hn : n ≠ 0) (en : r.f N = C n)
    (e : 4*(U*D^2+Z^3)+27*U^3=81*N) : (r.f D).natDegree = 0 := by
  rw [ed,natDegree_pow]
  suffices (r.f H).natDegree = 0 by simp [this]
  by_contra hh
  obtain ⟨b,W,u,d,L,J,hb,_,f⟩ := r.build cop ne na one_ne_zero
    (eu.trans (mul_one _).symm) (ed.trans (mul_one _).symm) (ez.trans (mul_one _).symm) e
  obtain ⟨h₀,h₀e⟩ := WildStop.of_zero_derivative (force_first hh cop (r.shifted f hb))
  obtain ⟨h,he⟩ := r.onto h₀
  have hr : r.f H = r.f (h^3) := by rw [map_pow,he,h₀e]
  rw [hr] at cop ne ed ez hh
  obtain ⟨b',W',u',d',L',J',hb',l',f'⟩ := r.build cop ne na one_ne_zero
    (eu.trans (mul_one _).symm) (ed.trans (mul_one _).symm) (ez.trans (mul_one _).symm) e
  exact r.impossible hh cop rfl hb' hn en l' f'

theorem constant_quotient (hu : r.f U ≠ 0) (hd : r.f D ≠ 0)
    {n : F} (hn : n ≠ 0) (en : r.f N = C n)
    (e : 4*(U*D^2+Z^3)+27*U^3=81*N) : (r.f D).natDegree = 0 := by
  obtain ⟨H₀,A₀,B₀,cop,na,ne,nb,eu,ed,ez⟩ := initial hu hd (r.residue e)
  obtain ⟨A,hA⟩ := r.onto A₀
  obtain ⟨H,hH⟩ := r.onto H₀
  rw [←hA] at cop na eu ez
  rw [←hH] at cop ne ed ez
  obtain ⟨b,W,u,d,L,J,hb,_,f⟩ := r.build cop ne na nb eu ed ez e
  have unit : IsUnit (r.f N) := en.symm ▸ (isUnit_iff_ne_zero.mpr hn).map C
  have ub : IsUnit (r.f b) := r.unit_common (hb.symm ▸ nb) unit f
  have cube : r.f b ^ 3 = r.f b := by
    rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit ub)]
    exact WildStop.cube_C _
  rw [←hb] at eu ed ez
  apply r.normalized (A:=A*b) (H:=H*b) _ _ _ _ _ _ hn en e
  · rw [map_mul,map_mul]
    exact (isCoprime_mul_unit_right ub _ _).mpr cop
  · rw [map_mul];exact mul_ne_zero ne ub.ne_zero
  · rw [map_mul];exact mul_ne_zero na ub.ne_zero
  · rw [map_mul,mul_pow,cube,eu]
  · rw [map_mul,mul_pow,cube,ed]
  · rw [map_mul,map_mul,ez]
    linear_combination r.f A*r.f H^2*cube

#print axioms normalized
#print axioms constant_quotient
end Reduction

noncomputable def intReduction : Reduction ℤ[X] where
  f := mapRingHom (Int.castRingHom F)
  onto := Polynomial.map_surjective _ (ZMod.ringHom_surjective _)
  ker x h := by
    have e : C (3:ℤ) = (3:ℤ[X]) := by norm_num
    rw [←e,C_dvd_iff_dvd_coeff]
    intro i
    have hi := congrArg (fun p : R => p.coeff i) h
    have hh : (x.coeff i : F) = 0 := by
      change (x.map (Int.castRingHom F)).coeff i = (0:R).coeff i at hi
      rw [coeff_map,coeff_zero] at hi
      exact hi
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh

theorem integer_constant {U D Z N : ℤ[X]} (hu : intReduction.f U ≠ 0)
    (hd : intReduction.f D ≠ 0) {n : F} (hn : n ≠ 0) (en : intReduction.f N = C n)
    (e : 4*(U*D^2+Z^3)+27*U^3=81*N) :
    intReduction.f D = C ((intReduction.f D).coeff 0) :=
  eq_C_of_natDegree_eq_zero (intReduction.constant_quotient hu hd hn en e)

#print axioms integer_constant
end ThreeCubesResearch.FX.WildTwo
