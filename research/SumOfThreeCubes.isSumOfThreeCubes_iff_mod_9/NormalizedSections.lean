import FiniteDenominators
import CheckedSectionFibers
import SecantCenters

/-! Identifying the secant family at a general nonzero target with the
checked family on the unit surface after a complex change of variables. -/

namespace ThreeCubesResearch.NormalizedSections

open Polynomial CubicPath SectionExpressions FiniteDenominators SecantCenters
open SeedCoefficients (rows)

noncomputable def dilate (r : ℂ) (P : Point ℂ) : Point ℂ := fun i => if i=3 then r*P i else P i

private theorem chord_dilate {r n : ℂ} (hr : r^3=n) (P Q : Point ℂ) :
    dilate r (chord n P Q)=chord 1 (dilate r P) (dilate r Q) := by
  have mix_eq (U V : Point ℂ) : mix 1 (dilate r U) (dilate r V)=mix n U V := by
    simp [mix,dilate,← hr]; ring
  funext i
  by_cases hi : i=3 <;> simp [chord,mix_eq,dilate,hi]; ring

private theorem chord_scale_right (c : ℂ) (P Q : Point ℂ) :
    chord 1 P (scale c Q)=scale (c^2) (chord 1 P Q) := by
  funext i
  simp [chord,mix,scale]; ring

private def hornerVal (cs : List ℤ) (x : ℂ) := cs.foldl (fun (d:ℂ) (a:ℤ) => x*d+(a:ℂ)) 0

private theorem poly_value (cs : List ℤ) (x : ℂ) :
    aeval x (poly cs)=hornerVal cs x := by
  have aux (l : List ℤ) (A : ℤ[X]) : aeval x (l.foldl (fun f c => X*f+C c) A)=
      l.foldl (fun (d:ℂ) (c:ℤ) => x*d+c) (aeval x A) := by
    induction l generalizing A with
    | nil => rfl
    | cons a l ih =>
      simp only [List.foldl_cons,ih,map_add,map_mul,aeval_X,aeval_C]; rfl
  simpa [poly,hornerVal] using aux cs 0

private theorem expression_horner (cs : List ℤ) (e : Expr) (x y : ℂ) :
    (horner e cs).value x y=hornerVal cs (e.value x y) := by
  have aux (l : List ℤ) (b : Expr) :
      (l.foldl (fun d a => e*d+.int a) b).value x y =
        l.foldl (fun (d:ℂ) (a:ℤ) => e.value x y*d+a) (b.value x y) := by
    induction l generalizing b with
    | nil => rfl
    | cons a l ih => exact ih _
  cases cs with
  | nil => change ((0:ℤ):ℂ)=0; norm_num
  | cons c l => simpa [horner,hornerVal,List.foldl,Expr.value] using aux l (.int c)

private theorem seed_eval (cs : Point (List ℤ)) (x y : ℂ) (i : Fin 4) :
    (seed cs .u i).value x y = hornerVal (cs i) (x^3) * (if i=3 then x else 1) := by
  change (horner (cube .u) (cs i)).value x y * Expr.value x y (if i=3 then .u else 1) = _
  rw [expression_horner]
  by_cases h : i=3 <;> simp [h,cube,Expr.value,pow_succ]

private theorem lifted_normal (cs : Point (List ℤ)) {n s : ℤ} {r : ℂ} (hr : r^3=n) (x y : ℂ) :
    dilate r (atComplex (lifted (fun i => poly (cs i)) n s) x) =
    fun i => (seed cs .u i).value (r*s*x) y := by
  funext i
  rw [seed_eval]
  have he : (r*(s:ℂ)*x)^3=n*((s:ℂ)*x)^3 := by rw [← hr]; ring
  by_cases h : i=3 <;> simp [dilate,atComplex,lifted,h,aeval_comp,poly_value,he]; ring

private theorem rich_eval (x y : ℂ) :
    (fun i => (richmond .v i).value x y) =
    let k := 3*y^3
    let h := 1-k+k^2
    ![(1+k)*h,3*k-1-k^3,3*k*(1-k),3*y*h] := by
  funext i
  fin_cases i <;> simp [richmond,cube,Expr.value,pow_succ,mul_assoc]

private theorem rich_normal {k s d n : ℤ} (hs : s≠0) {r : ℂ} (hr : r^3=n)
    (hk : n*d^3=9*k) (x y : ℂ) :
    dilate r (atComplex (richCurve k s d) y) =
      scale ((s:ℂ)^9) (fun i => (richmond .v i).value x (r*d*y/(3*s))) := by
  have hs' : (s:ℂ)≠0 := by exact_mod_cast hs
  have hkd : (n:ℂ)*d^3=9*k := by exact_mod_cast hk
  have he : 3*(r*d*y/(3*(s:ℂ)))^3=(k:ℂ)*y^3/s^3 := by
    field_simp
    linear_combination y^3*(d:ℂ)^3*hr+y^3*hkd
  have h3 : aeval y (3:ℤ[X])=(3:ℂ) := map_ofNat (aeval y) 3
  rw [rich_eval,he]
  funext i
  fin_cases i <;> simp [dilate,atComplex,richCurve,scale,h3] <;> field_simp

private theorem expr_chord (cs : Point (List ℤ)) (x y : ℂ) :
    (fun i => (secant cs i).value x y)=
      chord 1 (fun i => (seed cs .u i).value x y) (fun i => (richmond .v i).value x y) := by
  funext i
  simp [secant,polar,chord,mix,pow_two]

theorem finite_exceptional (j : Fin 5) {n s t k d : ℤ} (hn : n≠0) (hs : s≠0) (ht : t≠0)
    (hd : d≠0) (hk : n*d^3=9*k) :
    (exceptional n (lifted (fun i => poly (rows j i)) n s) (richCurve k t d)).Finite := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (n:ℂ) (by decide : 0<3)
  have hr0 : r≠0 := by
    rintro rfl
    exact hn (by exact_mod_cast (show (n:ℂ)=0 by simpa using hr.symm))
  have hs' : (s:ℂ)≠0 := by exact_mod_cast hs
  have ht' : (t:ℂ)≠0 := by exact_mod_cast ht
  have hd' : (d:ℂ)≠0 := by exact_mod_cast hd
  let f := fun x : ℂ => r*(s:ℂ)*x
  let g := fun y : ℂ => r*(d:ℂ)*y/(3*(t:ℂ))
  have hfi : Function.Injective f := mul_right_injective₀ (mul_ne_zero hr0 hs')
  have hgi : Function.Injective g := fun a b h =>
    mul_left_cancel₀ (mul_ne_zero hr0 hd') ((div_left_inj' (mul_ne_zero (by norm_num) ht')).mp h)
  have hfin := (CheckedSectionFibers.finite_bad (K:=ℂ) j).preimage (hfi.prodMap hgi).injOn
  apply hfin.subset
  rintro ⟨x,y⟩ ⟨hD,i,hi⟩
  let A := atComplex (lifted (fun i => poly (rows j i)) n s) x
  let B := atComplex (richCurve k t d) y
  have he : dilate r (chord (n:ℂ) A B) =
      scale (((t:ℂ)^9)^2) (fun i => (secant (rows j) i).value (f x) (g y)) := by
    rw [chord_dilate hr,show dilate r A=_ from lifted_normal _ hr x (g y),
      show dilate r B=_ from rich_normal ht hr hk (f x) y,chord_scale_right,expr_chord]
  have hz {l : Fin 4} (hl : chord (n:ℂ) A B l=0) :
      (secant (rows j) l).value (f x) (g y)=0 := by
    have hh := congrFun he l
    simp only [dilate,scale,hl,mul_zero,ite_self] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ (pow_ne_zero _ ht'))
  exact ⟨i,hz hi,hz hD⟩

end ThreeCubesResearch.NormalizedSections
