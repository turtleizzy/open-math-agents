module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.NumberTheory.FLT.Three
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The norm argument in Lemma 5 of Vaserstein's *Sums of cubes in polynomial
rings*, specialized to the rational field. -/

namespace ThreeCubesResearch.PolynomialSectionNorm

open Polynomial

private theorem stable {f : ℚ[X]} (hf : f.Monic) (g : ℚ[X]) {n t : ℕ}
    (hg : g.natDegree≤n) (ht : n≤t) :
    f.resultant g f.natDegree t=f.resultant g f.natDegree n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [resultant_add_right_deg _ _ _ _ _ hg,coeff_natDegree,hf.leadingCoeff,one_pow,one_mul]

/-- If `w` is a cube root of the residue class of `X` modulo `f`, the
constant coefficient of the monic normalization of `f` is a rational cube. -/
public theorem divisor_cube {f w : ℚ[X]} (hf : f≠0) (hw : w≠0) (h : f ∣ w^3-X) :
    ∃ k : ℚ, k^3=f.eval 0/f.leadingCoeff := by
  let p := f*C f.leadingCoeff⁻¹
  have hp : p.Monic := monic_mul_leadingCoeff_inv hf
  obtain ⟨r,hr⟩ := h
  let s := C f.leadingCoeff*r
  have he : X+p*s=w^3 := by
    have hh : f.leadingCoeff⁻¹*f.leadingCoeff=1 := inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf)
    have hh' := congrArg (C (R:=ℚ)) hh
    rw [map_mul,map_one] at hh'
    dsimp [p,s]; linear_combination -hr+f*r*hh'
  let n := s.natDegree+p.natDegree+1+(w^3).natDegree
  have h1 : s.natDegree+p.natDegree≤n := by dsimp [n]; omega
  have h2 : (w^3).natDegree≤n := by dsimp [n]; omega
  have h3 : 1≤n := by dsimp [n]; omega
  have e := resultant_add_mul_right (f:=p) (g:=X) (p:=s) (m:=p.natDegree) (n:=n) h1 (le_refl _)
  rw [he,stable hp _ le_rfl h2,stable hp _ (by simp : (X:ℚ[X]).natDegree≤1) h3,
    resultant_pow_right (f:=p) (g:=w) (m:=p.natDegree) (n:=3) le_rfl (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hw))] at e
  have eqX : p.resultant X p.natDegree 1=(-1)^p.natDegree*p.eval 0 := by
    calc
      _ = p.resultant (X^1) p.natDegree 1 := congrArg (fun t : ℚ[X] => p.resultant t p.natDegree 1) (pow_one X).symm
      _ = _ := by simpa only [mul_one,pow_one,coeff_zero_eq_eval_zero] using resultant_X_pow_right p p.natDegree 1 le_rfl
  rw [eqX] at e
  have sgn : ((-1:ℚ)^p.natDegree)^2=1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  refine ⟨(-1)^p.natDegree*p.resultant w p.natDegree w.natDegree,?_⟩
  rw [mul_pow,e,show f.eval 0/f.leadingCoeff=p.eval 0 by simp [p,div_eq_mul_inv]]
  linear_combination (p.eval 0)*((( -1:ℚ)^p.natDegree)^2+1)*sgn

private theorem quad_leading {f g : ℚ[X]} (hf : f≠0)
    (deg : g.natDegree=f.natDegree) (opp : g.leadingCoeff= -f.leadingCoeff) :
    (f^2-f*g+g^2).leadingCoeff=3*f.leadingCoeff^2 := by
  let N := f.natDegree
  have dg₁ : (f^2).natDegree≤N+N := by rw [natDegree_pow]; dsimp [N]; omega
  have dg₂ : (g^2).natDegree≤N+N := by rw [natDegree_pow,deg]; dsimp [N]; omega
  have dg : (f^2-f*g+g^2).natDegree≤N+N := natDegree_add_le_of_degree_le
    ((natDegree_sub_le _ _).trans (max_le dg₁ (natDegree_mul_le.trans (by simp [N,deg])))) dg₂
  have cf : (f^2-f*g+g^2).coeff (N+N)=3*f.leadingCoeff^2 := by
    have hg : g.natDegree≤N := le_of_eq deg
    rw [coeff_add,coeff_sub,pow_two,pow_two,coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl,
      coeff_mul_add_eq_of_natDegree_le le_rfl hg,coeff_mul_add_eq_of_natDegree_le hg hg]
    change f.leadingCoeff * f.leadingCoeff-f.leadingCoeff*g.coeff N+g.coeff N*g.coeff N=_
    rw [show N=g.natDegree from deg.symm,coeff_natDegree,opp]; ring
  have hn : 3*f.leadingCoeff^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf))
  exact (congrArg _ (natDegree_eq_of_le_of_coeff_ne_zero dg (cf.trans_ne hn))).trans cf

private theorem one_zero {f g h : ℚ[X]} (hs : f^3+g^3+h^3=X)
    (deg : g.natDegree=f.natDegree) (lt : h.natDegree<f.natDegree)
    (opp : g.leadingCoeff= -f.leadingCoeff) (g0 : g.eval 0=0) (h0 : h.eval 0≠0)
    (noThree : ∀ q : ℚ, q^3≠3) : False := by
  have e0 := congrArg (eval 0) hs
  simp only [eval_add,eval_pow,eval_X,g0] at e0
  have eh : h.eval 0= -f.eval 0 := (show Odd 3 by decide).pow_injective (by linear_combination e0)
  have fa : f.eval 0≠0 := by intro e; apply h0; simp [eh,e]
  have hf : f≠0 := by rintro rfl; simp at fa
  have ha := leadingCoeff_ne_zero.mpr hf
  have hh : h≠0 := by rintro rfl; simp at h0
  have lpair : (g+h).leadingCoeff= -f.leadingCoeff :=
    (leadingCoeff_add_of_degree_lt' (degree_lt_degree (by omega))).trans opp
  have lquad := quad_leading hf deg opp
  have pairNZ : g+h≠0 := leadingCoeff_ne_zero.mp (lpair.trans_ne (neg_ne_zero.mpr ha))
  have quadNZ : f^2-f*g+g^2≠0 := leadingCoeff_ne_zero.mp (lquad.trans_ne
    (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)))
  obtain ⟨k,ek⟩ := divisor_cube pairNZ hf (show g+h∣f^3-X from
    ⟨-(g^2-g*h+h^2),by linear_combination hs⟩)
  obtain ⟨l,el⟩ := divisor_cube quadNZ hh (show f^2-f*g+g^2∣h^3-X from
    ⟨-(f+g),by linear_combination hs⟩)
  rw [lpair,eval_add,g0,eh,zero_add,neg_div_neg_eq] at ek
  rw [lquad,eval_add,eval_sub,eval_mul,eval_pow,eval_pow,g0] at el
  norm_num at el
  have ln : l≠0 := by
    intro bad; rw [bad,zero_pow (by decide)] at el
    exact (div_ne_zero (pow_ne_zero _ fa) (mul_ne_zero (by norm_num) (pow_ne_zero _ ha))) el.symm
  apply noThree (k^2/l)
  rw [div_pow,div_eq_iff (pow_ne_zero _ ln),← pow_mul,mul_comm,pow_mul,ek,el]
  field_simp

private theorem opposite_leading {f g h : ℚ[X]} (e : f^3+g^3+h^3=X)
    (deg : g.natDegree=f.natDegree) (lt : h.natDegree<f.natDegree) :
    g.leadingCoeff= -f.leadingCoeff := by
  have cube (p : ℚ[X]) : (p^3).coeff (3*p.natDegree)=p.leadingCoeff^3 := by
    rw [← natDegree_pow,coeff_natDegree,leadingCoeff_pow]
  have hh : (h^3).natDegree<3*f.natDegree := by rw [natDegree_pow]; omega
  have hx : (X:ℚ[X]).natDegree<3*f.natDegree := by rw [natDegree_X]; omega
  have ec := congrArg (fun z : ℚ[X] => z.coeff (3*f.natDegree)) e
  simp only [coeff_add,cube,coeff_eq_zero_of_natDegree_lt hh,coeff_eq_zero_of_natDegree_lt hx,
    add_zero] at ec
  rw [← deg,cube] at ec
  exact (show Odd 3 by decide).pow_injective (by linear_combination ec)

/-- The lower-degree coordinate vanishes at zero, and the ratio of the
constant and leading coefficients of either higher coordinate is a cube.
The rational Fermat theorem for exponent three supplies `flt`. -/
private theorem common_zero_of_flt (flt : ∀ a b c : ℚ, a≠0 → b≠0 → c≠0 → a^3+b^3≠c^3)
    {f g h : ℚ[X]} (hs : f^3+g^3+h^3=X) (deg : g.natDegree=f.natDegree)
    (lt : h.natDegree<f.natDegree) :
    h.eval 0=0 ∧ ∃ k : ℚ, k^3=f.eval 0/f.leadingCoeff := by
  have opp := opposite_leading hs deg lt
  have noThree (q : ℚ) : q^3≠3 := by
    intro he
    have hn : q≠0 := by intro hz; norm_num [hz] at he
    apply flt 1 2 (q^2) (by norm_num) (by norm_num) (pow_ne_zero _ hn)
    rw [← pow_mul,mul_comm,pow_mul,he]; norm_num
  have hz : h.eval 0=0 := by
    by_contra h0
    by_cases g0 : g.eval 0=0
    · exact one_zero hs deg lt opp g0 h0 noThree
    by_cases f0 : f.eval 0=0
    · exact one_zero (f:=g) (g:=f) (h:=h) (by linear_combination hs) deg.symm (by omega)
        (by rw [opp,neg_neg]) f0 h0 noThree
    apply flt _ _ _ f0 g0 (neg_ne_zero.mpr h0)
    have he := congrArg (eval 0) hs
    simp only [eval_add,eval_pow,eval_X] at he
    linear_combination he
  have hf : f≠0 := by intro bad; simp [bad] at lt
  have hg : g≠0 := by intro bad; rw [bad,natDegree_zero] at deg; omega
  have lead : (f+h).leadingCoeff=f.leadingCoeff := leadingCoeff_add_of_degree_lt' (degree_lt_degree lt)
  have fn := leadingCoeff_ne_zero.mpr hf
  obtain ⟨k,ek⟩ := divisor_cube (leadingCoeff_ne_zero.mp (lead.trans_ne fn)) hg
    (show f+h∣g^3-X from ⟨-(f^2-f*h+h^2),by linear_combination hs⟩)
  exact ⟨hz,k,by simpa [lead,hz] using ek⟩

public theorem common_zero {f g h : ℚ[X]} (hs : f^3+g^3+h^3=X)
    (deg : g.natDegree=f.natDegree) (lt : h.natDegree<f.natDegree) :
    h.eval 0=0 ∧ ∃ k : ℚ, k^3=f.eval 0/f.leadingCoeff :=
  common_zero_of_flt (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) hs deg lt

public theorem cube_ne_two (r : ℚ) : r^3≠2 := by
  intro e
  have nr : r≠0 := by intro h; norm_num [h] at e
  exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) 1 1 r one_ne_zero one_ne_zero nr (by rw [e]; norm_num)

end ThreeCubesResearch.PolynomialSectionNorm
