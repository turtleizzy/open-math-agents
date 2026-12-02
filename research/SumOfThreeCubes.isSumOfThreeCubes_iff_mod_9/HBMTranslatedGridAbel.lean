import HBMTranslatedInterval

/-! Summation by parts for frequencies lying in one grid cell. In each
coordinate the perturbation has variation at most 1+2π, uniformly in S. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedGridAbel
open Finset

abbrev Cut (S : ℕ) := Option (Fin S)

def mask {S : ℕ} (k : Cut S) (x : ℕ) : ℂ := match k with
  | none => 1
  | some j => if x≤j.val then 1 else 0

def coeff {S : ℕ} (d : ℂ) (k : Cut S) : ℂ := match k with
  | none => d^S
  | some j => d^j.val-d^(j.val+1)

def weight {S : ℕ} (k : Cut S) : ℝ := match k with
  | none => 1
  | some _ => 2*Real.pi/S

theorem mask_norm {S : ℕ} (k : Cut S) (x : ℕ) : ‖mask k x‖≤1 := by
  cases k with
  | none => simp [mask]
  | some j => by_cases hx : x≤j.val <;> simp [mask,hx]

theorem weight_sum {S : ℕ} (sp : 0<S) :
    (∑ k : Cut S,weight k)=1+2*Real.pi := by
  rw [Fintype.sum_option]
  simp only [weight,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [(Nat.cast_pos (α:=ℝ).2 sp).ne']

theorem expansion {S : ℕ} (d : ℂ) (x : ℕ) (hx : x≤S) :
    (∑ k : Cut S,coeff d k*mask k x)=d^x := by
  rw [Fintype.sum_option]
  let f (k : ℕ) := d ^ max x k
  have e (k : Fin S) : coeff d (some k)*mask (some k) x=f k.val-f (k.val+1) := by
    by_cases hk : x≤k.val
    · simp [coeff,mask,hk,f,max_eq_right (hk.trans (Nat.le_succ _))]
    · have hg : k.val+1≤x := by omega
      simp [coeff,mask,hk,f,max_eq_left (Nat.le_of_succ_le hg),max_eq_left hg]
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun n => f n-f (n+1)),sum_range_sub']
  simp [f,coeff,mask,max_eq_right hx]

theorem weight_nonneg {S : ℕ} (k : Cut S) : 0≤weight k := by
  cases k <;> simp [weight]; positivity

theorem coeff_norm {S : ℕ} (d : ℂ) (unit : ‖d‖=1) (h : ‖d-1‖≤2*Real.pi/S)
    (k : Cut S) : ‖coeff d k‖≤weight k := by
  cases k with
  | none => simp [coeff,weight,unit]
  | some j =>
    rw [coeff,pow_succ,←mul_one_sub,norm_mul,norm_pow,unit,one_pow,one_mul,norm_sub_rev]
    exact h

def e (t : ℝ) : ℂ := Complex.exp (Complex.I*((2*Real.pi*t:ℝ):ℂ))

theorem e_unit (t : ℝ) : ‖e t‖=1 := Complex.norm_exp_I_mul_ofReal _

theorem e_add (s t : ℝ) : e (s+t)=e s*e t := by
  unfold e
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem e_small {S : ℕ} {t : ℝ} (tn : 0≤t) (ts : t≤1/(S:ℝ)) :
    ‖e t-1‖≤2*Real.pi/S := by
  apply (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi*t)).trans
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤2*Real.pi*t)]
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left ts (show 0≤2*Real.pi by positivity)

#print axioms expansion
#print axioms coeff_norm
#print axioms weight_sum
end ThreeCubesResearch.HBMTranslatedGridAbel
