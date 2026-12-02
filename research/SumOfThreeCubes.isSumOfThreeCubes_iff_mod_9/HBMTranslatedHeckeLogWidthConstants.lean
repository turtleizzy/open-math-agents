import HBMTranslatedHeckeLandauStep

/-! Field-independent arithmetic and the choice of a strip parameter for
the finite-difference zero-free argument. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeLogWidthConstants
open HBMTranslatedHeckeLandauHorizontal

theorem constants (A ε : ℝ) (a1 : 1≤A) (ep : 0<ε) :
    ∃ k : ℝ,0<k ∧ ∀ P : ℝ,1≤P → let η:=k/(1+Real.log P)
      let D:=error (Real.log (8*A*P))
      0<η ∧ η≤1/32 ∧ 4*η<ε ∧ Real.exp (15*η*D)≤4/3 := by
  let U:=Real.log (8*A)
  let C:=error (U+1)
  have ap : 0<A := zero_lt_one.trans_le a1
  have up : 0≤U := Real.log_nonneg (by linarith)
  have lp : 0<Real.log (4/3) := Real.log_pos (by norm_num)
  have le : 0<Real.log 8 := Real.log_pos (by norm_num)
  have cp : 0<C := by dsimp [C,error];positivity
  let k:=min (1/32) (min (ε/8) (Real.log (4/3)/(15*C)))
  have kp : 0<k := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have ks : k≤1/32 := min_le_left _ _
  have ke : k≤ε/8 := (min_le_right _ _).trans (min_le_left _ _)
  have kc : k≤Real.log (4/3)/(15*C) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨k,kp,?_⟩
  intro P p1
  let l:=Real.log P
  have l0 : 0≤l := Real.log_nonneg p1
  have h1 : 1≤1+l := by linarith
  have hp : 0<1+l := zero_lt_one.trans_le h1
  let η:=k/(1+l)
  have yp : 0<η := div_pos kp hp
  have yk : η≤k := div_le_self kp.le h1
  refine ⟨yp,yk.trans ks,by change 4*η<ε;linarith,?_⟩
  rw [←Real.exp_log (by norm_num : (0:ℝ)<4/3),Real.exp_le_exp]
  have logEq : Real.log (8*A*P)=U+l := Real.log_mul (by positivity) ((zero_lt_one.trans_le p1).ne')
  have bound : error (U+l)≤C*(1+l) := by
    have ldiv : 0≤1/Real.log (4/3)*Real.log 8 := by positivity
    dsimp only [error,C]
    rw [div_eq_mul_inv] at ldiv
    simp only [div_eq_mul_inv]
    nlinarith [mul_nonneg l0 up,mul_nonneg (mul_nonneg l0 up) ldiv,mul_nonneg up ldiv,
      mul_nonneg l0 ldiv]
  rw [logEq]
  change 15*η*error (U+l)≤Real.log (4/3)
  apply (mul_le_mul_of_nonneg_left bound (by positivity : 0≤15*η)).trans
  have eq : 15*η*(C*(1+l))=k*(15*C) := by dsimp [η];field_simp
  rw [eq]
  exact (le_div_iff₀ (by positivity)).1 kc

theorem contradiction {U u L l T t E : ℝ} (uu : 0≤U) (ll : 0≤L) (tt : 0≤T)
    (up : 0<u) (lp : 0<l) (tp : 0<t)
    (hu : U≤5*u) (hl : L≤(17/64)*(l*Real.exp E)) (ht : T≤t*Real.exp E)
    (he : Real.exp (5*E)≤4/3) (anti : u^3*l^4*t≤U^3*L^4*T) : False := by
  have full : U^3*L^4*T≤(5*u)^3*((17/64)*(l*Real.exp E))^4*(t*Real.exp E) := by gcongr
  have eq : (5*u)^3*((17/64)*(l*Real.exp E))^4*(t*Real.exp E)=
      u^3*l^4*t*(5^3*(17/64)^4*Real.exp (5*E)) := by
    rw [show Real.exp (5*E)=Real.exp E^5 by simpa using Real.exp_nat_mul E 5];ring
  rw [eq] at full
  have prod : 0<u^3*l^4*t := by positivity
  have c := (le_mul_iff_one_le_right prod).1 (anti.trans full)
  nlinarith

#print axioms constants
#print axioms contradiction
end ThreeCubesResearch.HBMTranslatedHeckeLogWidthConstants
