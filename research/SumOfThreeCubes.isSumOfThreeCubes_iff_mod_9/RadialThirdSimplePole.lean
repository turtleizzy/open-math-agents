module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace ThreeCubesResearch.RadialThirdSimplePole
open Polynomial

variable {K : Type*} [Field K] [CharZero K]

public noncomputable def normPoly (f g : K[X]) := g^9+3*f*g^6-f^3
public noncomputable def wronskian (f g : K[X]) := derivative f*g-3*f*derivative g

omit [CharZero K] in
public theorem derivative_identity (f g : K[X]) :
    g*derivative (normPoly f g)-9*derivative g*normPoly f g =
      3*(g^6-f^2)*wronskian f g := by
  simp [normPoly,wronskian,derivative_sub,derivative_add,derivative_mul,derivative_pow,C_ofNat]
  ring

private theorem unit_at_norm_root (x y : K) (hxy : x≠0 ∨ y≠0)
    (h : y^9+3*x*y^6-x^3=0) : 3*(y^6-x^2)≠0 := by
  have hy : y≠0 := by
    intro hz
    subst y
    simp at h
    simp [h] at hxy
  apply mul_ne_zero (by norm_num)
  intro hzero
  have alg : (x-y^3)*(x+y^3)=0 := by linear_combination -hzero
  rcases mul_eq_zero.mp alg with he|he
  · have e : x=y^3 := by linear_combination he
    rw [e] at h
    have ev : (3:K)*y^9=0 := by linear_combination h
    exact (mul_ne_zero (by norm_num) (pow_ne_zero _ hy)) ev
  · have e : x= -y^3 := by linear_combination he
    rw [e] at h
    have ev : y^9=0 := by linear_combination -h
    exact pow_ne_zero _ hy ev

/-- Once the degree bounds of a cubic tangent family are given, the
degree-27 norm polynomial necessarily has a simple geometric root. -/
public theorem simple_pole (f g : K[X]) (hn : (normPoly f g).Splits)
    (hc : ∀ x : K, f.eval x≠0 ∨ g.eval x≠0)
    (hw : wronskian f g≠0)
    (hdeg : 2*(wronskian f g).natDegree < (normPoly f g).natDegree) :
    ∃ x : K, (normPoly f g).rootMultiplicity x=1 := by
  classical
  let P := normPoly f g
  let L := wronskian f g
  let A : K[X] := 3*(g^6-f^2)
  have hp : P≠0 := by
    intro h
    change 2*L.natDegree < P.natDegree at hdeg
    simp [h] at hdeg
  by_contra! many
  have le : P.roots ≤ L.roots+L.roots := by
    apply Multiset.le_iff_count.mpr
    intro x
    simp only [Multiset.count_add,Polynomial.count_roots]
    by_cases h0 : P.rootMultiplicity x=0
    · omega
    have hroot := (rootMultiplicity_pos hp).mp (Nat.pos_of_ne_zero h0)
    have he : (g.eval x)^9+3*(f.eval x)*(g.eval x)^6-(f.eval x)^3=0 := by
      simpa [P,normPoly,Polynomial.IsRoot,eval_sub,eval_add,eval_mul,eval_pow] using hroot
    have ha : A.eval x≠0 := by
      simpa [A,eval_sub,eval_mul,eval_pow] using unit_at_norm_root _ _ (hc x) he
    have ha0 : A≠0 := fun h => ha (by rw [h]; simp)
    let e := P.rootMultiplicity x-1
    have div0 : (X-C x)^e ∣ P :=
      (pow_dvd_pow _ (Nat.sub_le _ 1)).trans (P.pow_rootMultiplicity_dvd x)
    have div1 : (X-C x)^e ∣ derivative P :=
      pow_sub_one_dvd_derivative_of_pow_dvd (P.pow_rootMultiplicity_dvd x)
    have hd : (X-C x)^e ∣ A*L := by
      change _ ∣ 3*(g^6-f^2)*wronskian f g
      rw [←derivative_identity]
      exact dvd_sub (dvd_mul_of_dvd_right div1 _) (dvd_mul_of_dvd_right div0 _)
    have lower := (le_rootMultiplicity_iff (mul_ne_zero ha0 hw)).2 hd
    rw [rootMultiplicity_mul (mul_ne_zero ha0 hw),rootMultiplicity_eq_zero ha,zero_add] at lower
    have h1 : P.rootMultiplicity x≠1 := many x
    change P.rootMultiplicity x-1≤L.rootMultiplicity x at lower
    omega
  have count := Multiset.card_le_card le
  rw [←hn.natDegree_eq_card_roots,Multiset.card_add] at count
  have bound := card_roots' L
  change P.natDegree≤L.roots.card+L.roots.card at count
  change 2*L.natDegree<P.natDegree at hdeg
  omega

/-- The degree hypotheses supplied by the tangent cubic suffice to obtain a simple root. -/
public theorem simple_pole_of_degrees (f g : K[X]) (hn : (normPoly f g).Splits)
    (hcop : IsCoprime g f) (hg : g.natDegree=3) (hf : f.natDegree≤9)
    (hd : (normPoly f g).natDegree=27) : ∃ x : K, (normPoly f g).rootMultiplicity x=1 := by
  have h3 : IsUnit (3 : K[X]) := by
    simpa only [C_ofNat] using (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num : (3:K)≠0)))
  have hg' : g.derivative≠0 := by simp [derivative_eq_zero,hg]
  have hw : wronskian f g≠0 := by
    intro h
    have hprod : g ∣ (3*f)*g.derivative := by
      rw [←sub_eq_zero.mp h]
      exact dvd_mul_left _ _
    have hdiv := ((isCoprime_mul_unit_left_right h3 g f).mpr hcop).dvd_of_dvd_mul_left hprod
    have lower := natDegree_le_of_dvd hdiv hg'
    have upper := natDegree_derivative_le g
    omega
  have hc : ∀ x : K, f.eval x≠0 ∨ g.eval x≠0 := by
    intro x
    by_contra! bad
    obtain ⟨a,b,eq⟩ := hcop
    have := congrArg (eval x) eq
    simp [bad.1,bad.2] at this
  apply simple_pole f g hn hc hw
  have l := natDegree_mul_le (p:=derivative f) (q:=g)
  have r := natDegree_mul_le (p:=3*f) (q:=derivative g)
  have c : (3*f).natDegree≤f.natDegree := by simpa only [C_ofNat] using natDegree_C_mul_le (3:K) f
  have w := natDegree_sub_le (derivative f*g) (3*f*derivative g)
  have df := natDegree_derivative_le f
  have dg := natDegree_derivative_le g
  unfold wronskian
  omega

end ThreeCubesResearch.RadialThirdSimplePole
#print axioms ThreeCubesResearch.RadialThirdSimplePole.derivative_identity
#print axioms ThreeCubesResearch.RadialThirdSimplePole.simple_pole
#print axioms ThreeCubesResearch.RadialThirdSimplePole.simple_pole_of_degrees
