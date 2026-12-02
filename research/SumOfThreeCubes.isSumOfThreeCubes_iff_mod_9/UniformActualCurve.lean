import UniformGeometry
import UniformCurve
import UniformFirstSurface
import UniformRichmondCurve
import UniformEndpoints
import FirstPathCongruence

/-! Forming the actual integral secant path with both prescribed signed
endpoint scalars and rational coprimality of its coordinate polynomials. -/
namespace ThreeCubesResearch.UniformActualCurve
open Polynomial CubicPath SecantCenters UniformFirstPath UniformProjection UniformFiberBezout
open UniformRichmond UniformEndpoints FirstPathCongruence

noncomputable def firstPath (n v : ℤ) (j : Fin 14) : Point ℤ[X] :=
  actual (C n) j (C v*X)

noncomputable def lastPath (d k s : ℤ) (o : Bool) : Point ℤ[X] :=
  rho o (curve (C d) (C k) (C s) X)

private theorem map_rho {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (o : Bool) (P : Point R) : φ ∘ rho o P=rho o (φ ∘ P) := by
  cases o <;> funext i <;> fin_cases i <;> rfl

private theorem eval_first {R : Type*} [CommRing R] (n v : ℤ) (j : Fin 14)
    (y : R) : (eval₂RingHom (Int.castRingHom R) y) ∘ firstPath n v j=actual (n:R) j ((v:R)*y) := by
  let φ := eval₂RingHom (Int.castRingHom R) y
  have en : φ (C n)=(n:R) := by simp [φ]
  have ev : φ (C v*X)=(v:R)*y := by rw [map_mul]; simp [φ]
  exact (actual_map φ (C n) (C v*X) j).trans (congrArg₂ (fun b t => actual b j t) en ev)

private theorem eval_last {R : Type*} [CommRing R] (d k s : ℤ) (o : Bool) (y : R) :
    (eval₂RingHom (Int.castRingHom R) y) ∘ lastPath d k s o=rho o (curve (d:R) (k:R) (s:R) y) := by
  rw [lastPath,map_rho,map_curve]
  simp

theorem actual_initial (n : ℤ) (j : Fin 14) :
    actual n j 0=inf (axis j) (initialScale j) := by
  have h := actual_scale n 0 0 j
  simp only [zero_mul,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero] at h
  rw [h,_root_.funext (initial_reference j),first_inf]
  have f (z : Fin 3) (s : ℤ) : twist 0 (inf z s)=inf z s := by
    fin_cases z <;> funext i <;> fin_cases i <;> simp [twist,inf]
  exact f _ _

private theorem py (n v t : ℤ) (j : Fin 14) : atParam (firstPath n v j) t=actual n j (v*t) := by
  have h := eval_first n v j t
  funext i
  change ((firstPath n v j) i).eval t=_
  simpa [Function.comp_def,eval₂_eq_eval_map] using congrFun h i
private theorem qy (d k s t : ℤ) (o : Bool) :
    atParam (lastPath d k s o) t=rho o (curve d k s t) := by
  have h := eval_last d k s o t
  funext i
  change ((lastPath d k s o) i).eval t=_
  simpa [Function.comp_def,eval₂_eq_eval_map] using congrFun h i

theorem exists_path {n d k s v : ℤ} (j : Fin 14) (hn : n≠0) (hd : d≠0) (hs : s≠0)
    (hv : v≠0) (hdk : n*d^3=9*k) (hbase : ∀ x : ℂ, ∃ i, first j x i≠0) :
    let E := actual n j v
    let B := rho (omitZero j) (curve d k s 1)
    let i := axis j
    let l := other (omitZero j)
    E 3≠0 → B 3≠0 → pair i B≠0 → pair l E≠0 →
    ∃ F : Point ℤ[X], (∀ t, On n (atParam F t)) ∧
      atParam F 0=scale (-(initialScale j)^2*pair i B) (UniformEndpoints.refl i B) ∧
      atParam F 1=scale (s^18*pair l E) (UniformEndpoints.refl l E) ∧
      ∀ z : Fin 3, IsCoprime ((F 3).map (Int.castRingHom ℚ)) ((F z.castSucc).map (Int.castRingHom ℚ)) := by
  intro E B i l hE hB hpi hpl
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (n:ℂ) (by decide : 0<3)
  have rn : r≠0 := by rintro rfl; exact hn (by exact_mod_cast (by simpa using hr.symm : (n:ℂ)=0))
  have sc : (s:ℂ)≠0 := by exact_mod_cast hs
  have dc : (d:ℂ)≠0 := by exact_mod_cast hd
  have vc : (v:ℂ)≠0 := by exact_mod_cast hv
  have dk : r^3*(d:ℂ)^3=9*(k:ℂ) := by rw [hr]; exact_mod_cast hdk
  have fin : (exceptional n (firstPath n v j) (lastPath d k s (omitZero j))).Finite := by
    apply UniformGeometry.finite j hr (pow_ne_zero 9 sc) (mul_ne_zero rn vc)
      (div_ne_zero (mul_ne_zero rn dc) (mul_ne_zero (by norm_num : (3:ℂ)≠0) sc)) _ _ hbase
    · intro x
      have ef : atComplex (firstPath n v j) x=actual (n:ℂ) j ((v:ℂ)*x) := eval_first n v j x
      rw [ef,←hr,twist_actual,mul_assoc]
    · intro x
      let o := omitZero j
      have ef : atComplex (lastPath d k s o) x=rho o (curve (d:ℂ) (k:ℂ) (s:ℂ) x) := eval_last d k s o x
      rw [ef]
      have corr := normalized_div sc dk x
      have arg : r*(d:ℂ)*x/(3*(s:ℂ))=r*d/(3*s)*x := by ring
      rw [arg] at corr
      have compat (P : Point ℂ) : twist r (rho o P)=rho o (twist r P) := by
        cases o <;> funext z <;> fin_cases z <;> rfl
      rw [compat,corr]
      have comm (w : Bool) (c : ℂ) (p : Point ℂ) : rho w (scale c p)=scale c (rho w p) := by
        cases w <;> funext i <;> fin_cases i <;> rfl
      exact comm o _ _
  have rd (z : Fin 3) (P : Point ℤ) : UniformEndpoints.refl z P 3=P 3 := by fin_cases z <;> rfl
  apply UniformCurve.prescribed (v₀:=1) (v₁:=0) (firstPath n v j) (lastPath d k s (omitZero j))
  · exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (initial_nonzero j))) hpi
  · exact mul_ne_zero (pow_ne_zero _ hs) hpl
  · simpa only [rd] using hB
  · simpa only [rd] using hE
  · intro t; rw [py]; exact on_actual ..
  · intro t; rw [qy]; exact on_permute _ (on_curve hdk ..)
  · rw [py,qy,mul_zero,actual_initial,left]
  · rw [py,qy,mul_one,at_zero]
    have zz : rho (omitZero j) ![s^9,-s^9,0,0]=inf l (s^9) := perm_inf (omitZero j) (s^9)
    rw [zz,right,←pow_mul]
  · exact fin

#print axioms exists_path
end ThreeCubesResearch.UniformActualCurve
