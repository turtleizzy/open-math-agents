import MovingPairCancellationIdentity
import PrimeDenominatorForms
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! Exact denominator of the third point on an integral primitive line.
The factorization supplies rational root multiplicities automatically. -/
noncomputable section
namespace ThreeCubesResearch.PrimeChordDirections
open Polynomial AffineCongruenceLattice

def lin (t : ℚ) : ℤ[X] := C (t.den:ℤ)*X+C (-t.num)
private theorem den_ne (t : ℚ) : (t.den:ℤ)≠0 := by exact_mod_cast t.den_ne_zero

private theorem lin_degree (t : ℚ) : (lin t).natDegree=1 := natDegree_linear (den_ne t)
private theorem lin_lc (t : ℚ) : (lin t).leadingCoeff=(t.den:ℤ) := leadingCoeff_linear (den_ne t)
private theorem lin_ne (t : ℚ) : lin t≠0 := by
  intro h; have a:=lin_degree t; simp [h] at a

private theorem lin_prim (t : ℚ) : (lin t).IsPrimitive := by
  intro z hz
  have all := (C_dvd_iff_dvd_coeff _ _).mp hz
  have a := all 0
  have b := all 1
  simp only [lin,coeff_add,coeff_C_mul_X,coeff_C] at a b
  norm_num at a b
  have co : IsCoprime t.num (t.den:ℤ) := by
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    simpa [Int.gcd] using t.reduced
  exact co.isUnit_of_dvd' a b

private theorem den_times (t : ℚ) : (t.den:ℚ)*t=t.num := by
  have h := (div_eq_iff (show (t.den:ℚ)≠0 by exact_mod_cast t.den_ne_zero)).mp t.num_div_den
  linear_combination -h

private theorem lin_ev (t u : ℚ) : aeval u (lin t)=(t.den:ℚ)*(u-t) := by
  simp [lin]; linear_combination den_times t

private theorem peel (f : ℤ[X]) (t : ℚ) (ht : aeval t f=0) :
    ∃g : ℤ[X], f=lin t*g := by
  apply (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (lin_prim t)).mpr
  have root : X-C t ∣ f.map (Int.castRingHom ℚ) := by
    apply dvd_iff_isRoot.mpr
    simpa [Polynomial.IsRoot,aeval_def,eval₂_eq_eval_map] using ht
  have eqn : (lin t).map (Int.castRingHom ℚ)=C (t.den:ℚ)*(X-C t) := by
    apply Polynomial.funext
    intro z
    simp [lin]
    linear_combination den_times t
  rw [eqn]
  have un : IsUnit (C (t.den:ℚ) : ℚ[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by exact_mod_cast t.den_ne_zero))
  exact (un.mul_left_dvd).mpr root

theorem cubic_roots (f : ℤ[X]) (deg : f.natDegree=3) {s t : ℚ} (ne : s≠t)
    (hs : aeval s f=0) (ht : aeval t f=0) :
    ∃u : ℚ, aeval u f=0 ∧
      f.leadingCoeff.natAbs=f.content.natAbs*s.den*t.den*u.den := by
  obtain ⟨g,hg⟩:=peel f s hs
  have gf : g≠0 := by rintro rfl; simp [hg] at deg
  have dg : g.natDegree=2 := by rw [hg,natDegree_mul (lin_ne _) gf,lin_degree] at deg; omega
  have gt : aeval t g=0 := by
    rw [hg,map_mul,lin_ev] at ht
    exact (mul_eq_zero.mp ht).resolve_left (mul_ne_zero (by exact_mod_cast s.den_ne_zero) (sub_ne_zero.mpr ne.symm))
  obtain ⟨h,hh⟩:=peel g t gt
  have hn : h≠0 := by rintro rfl; simp [hh] at dg
  have dh : h.natDegree=1 := by rw [hh,natDegree_mul (lin_ne _) hn,lin_degree] at dg; omega
  have dr : (h.map (Int.castRingHom ℚ)).degree=1 := by
    rw [degree_map_eq_of_injective (Int.cast_injective (α:=ℚ)), degree_eq_natDegree hn,dh]; rfl
  obtain ⟨u,hu⟩:=exists_root_of_degree_eq_one dr
  have he : aeval u h=0 := by simpa [Polynomial.IsRoot,aeval_def,eval₂_eq_eval_map] using hu
  obtain ⟨b,hb⟩:=peel h u he
  have bn : b≠0 := by rintro rfl; simp [hb] at dh
  have db : b.natDegree=0 := by rw [hb,natDegree_mul (lin_ne _) bn,lin_degree] at dh; omega
  obtain ⟨z,hz⟩ : ∃z : ℤ,b=C z := ⟨b.coeff 0,eq_C_of_natDegree_eq_zero db⟩
  refine ⟨u,by rw [hg,hh,map_mul,map_mul,he]; ring,?_⟩
  have ct (w : ℚ) := isPrimitive_iff_content_eq_one.mp (lin_prim w)
  rw [hg,hh,hb,hz]
  simp only [leadingCoeff_mul,lin_lc,leadingCoeff_C,content_mul,ct,content_C,one_mul,Int.natAbs_mul,Int.natAbs_natCast]
  rw [←Int.abs_eq_normalize]
  simp only [Int.natAbs_abs]
  ring

def restrict (O V : Vec ℤ) (m : ℤ) : ℤ[X] :=
  C (F V)*X^3+C (3*polar V O)*X^2+C (3*polar O V)*X+C (F O-m)

def point (O V : Vec ℤ) (t : ℚ) : Vec ℚ := fun i => O i+t*V i

private theorem restriction_eval (O V : Vec ℤ) (m : ℤ) (t : ℚ) :
    aeval t (restrict O V m)=F (point O V t)-m := by
  have three : (aeval t) (3:ℤ[X])=(3:ℚ) := map_ofNat _ _
  simp [restrict,F,point,polar,three]
  ring

theorem residual_point (O V : Vec ℤ) (m : ℤ) (dir : F V≠0) {s t : ℚ}
    (ne : s≠t) (hs : F (point O V s)=m) (ht : F (point O V t)=m) :
    ∃u : ℚ, F (point O V u)=m ∧
      (F V).natAbs=(restrict O V m).content.natAbs*s.den*t.den*u.den := by
  have deg : (restrict O V m).natDegree=3 := by unfold restrict; compute_degree!
  have lc : (restrict O V m).leadingCoeff=F V := by
    rw [leadingCoeff,deg]; simp only [restrict,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
    norm_num
  obtain ⟨u,hu,r⟩:=cubic_roots (restrict O V m) deg ne
    (by rw [restriction_eval,hs]; ring) (by rw [restriction_eval,ht]; ring)
  exact ⟨u,sub_eq_zero.mp ((restriction_eval ..).symm.trans hu),lc ▸ r⟩

theorem integral_of_small_direction (O V : Vec ℤ) (m : ℤ) (dir : F V≠0) {s t : ℚ}
    (ne : s≠t) (hs : F (point O V s)=m) (ht : F (point O V t)=m)
    (small : (F V).natAbs<2*((restrict O V m).content.natAbs*s.den*t.den)) :
    SumOfThreeCubes.IsSumOfThreeCubes m := by
  obtain ⟨u,hu,r⟩ := residual_point O V m dir ne hs ht
  have ud : u.den=1 := by
    by_contra h
    have two : 2≤u.den := by have := u.den_pos; omega
    have bad := Nat.mul_le_mul_left ((restrict O V m).content.natAbs*s.den*t.den) two
    omega
  let w := u.num
  have hw : (w:ℚ)=u := by simpa [w,ud] using u.num_div_den
  rw [←hw] at hu
  exact ⟨O 0+w*V 0,O 1+w*V 1,O 2+w*V 2,by
    dsimp [F,point] at hu
    exact_mod_cast hu.symm⟩

#print axioms cubic_roots
#print axioms residual_point
#print axioms integral_of_small_direction
end ThreeCubesResearch.PrimeChordDirections
