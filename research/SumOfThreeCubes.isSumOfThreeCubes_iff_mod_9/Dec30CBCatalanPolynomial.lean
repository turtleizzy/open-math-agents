import Dec30CBCatalanEstimate
import Dec30IXConeSparse

/-! Integral sparse Padé polynomials with full contact at one. -/

noncomputable section
namespace ThreeCubesResearch.Bridge.Catalan

open NX.Toric
open scoped Classical

set_option maxHeartbeats 2500000

section Factors

namespace Pad

def factors (i : ℕ) : ℕ → ℤ
  | 0 => 1
  | j+1 => ((i:ℤ)-(3*j+2))*factors i j

def scale (i j : ℕ) : ℤ := 3^j*factors i j / (j.factorial:ℤ)

theorem factors_eq (v j : ℕ) :
    factors (3*v+2) j=3^j*(v.descFactorial j:ℤ) := by
  induction j with
  | zero => simp [factors]
  | succ j ih =>
    rw [factors,ih,Nat.descFactorial_succ]
    by_cases h : j≤v
    · rw [Nat.cast_mul,Nat.cast_sub h]
      push_cast
      ring
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : v<j)]
    simp

theorem factors_mod {i v u : ℕ} (e : (i:ZMod u)=(v:ZMod u)) (j : ℕ) :
    (factors i j:ZMod u)=(factors v j:ZMod u) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [factors,factors]
    push_cast
    rw [ih,e]

theorem factors_dvd (i j : ℕ) : (j.factorial:ℤ)∣3^j*factors i j := by
  let e := j.factorial.factorization 3
  let u := j.factorial / 3^e
  have l : 3^e*u=j.factorial := Nat.ordProj_mul_ordCompl_eq_self _ _
  have u0 : NeZero u := ⟨by
    intro f
    rw [f,mul_zero] at l
    exact j.factorial_ne_zero l.symm⟩
  have g : ¬3∣u := Nat.not_dvd_ordCompl Nat.prime_three j.factorial_ne_zero
  have c : IsUnit (3:ZMod u) := by
    simpa using (ZMod.isUnit_iff_coprime 3 u).mpr (Nat.prime_three.coprime_iff_not_dvd.mpr g)
  obtain ⟨t,y⟩ := (c.dvd : (3:ZMod u)∣(i:ZMod u)-2)
  have r : (i:ZMod u)=((3*t.val+2:ℕ):ZMod u) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact sub_eq_iff_eq_add.mp y
  have b : (u:ℤ)∣factors i j := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,factors_mod r j,factors_eq,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply dvd_mul_of_dvd_right
    exact_mod_cast (show u∣j.factorial from ⟨3^e,by rw [←l,mul_comm]⟩).trans
      (Nat.factorial_dvd_descFactorial t.val j)
  have a : e≤j := by
    unfold e
    rw [Nat.factorization_def _ Nat.prime_three]
    have : Fact (3:ℕ).Prime := ⟨Nat.prime_three⟩
    exact padicValNat_factorial_le _ _
  rw [←l,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_dvd_mul (pow_dvd_pow _ a) b

theorem scale_eq (i j : ℕ) : scale i j * j.factorial=3^j*factors i j :=
  Int.ediv_mul_cancel (factors_dvd i j)

theorem scale_zero (i : ℕ) : scale i 0=1 := by simp [scale,factors]

theorem scale_next (i j : ℕ) :
    ((j:ℤ)+1)*scale i (j+1)=3*((i:ℤ)-(3*j+2))*scale i j := by
  have h := scale_eq i (j+1)
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,factors,pow_succ] at h
  apply mul_right_cancel₀ (by exact_mod_cast j.factorial_ne_zero : (j.factorial:ℤ)≠0)
  linear_combination h-3*((i:ℤ)-(3*j+2))*scale_eq i j

theorem hole {i j : ℕ} (h : i<j) : scale (3*i+2) j=0 := by
  unfold scale
  rw [factors_eq,Nat.descFactorial_eq_zero_iff_lt.mpr h]
  simp

#print axioms factors_dvd
#print axioms scale_next

end Pad

end Factors

section Poly

namespace Pad
open Polynomial Finset

theorem scale_bound (i j : ℕ) : |scale i j|≤9^j*((i+j).choose j:ℤ) := by
  induction j with
  | zero => simp [scale_zero]
  | succ j ih =>
    have h := congrArg abs (scale_next i j)
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(j:ℤ)+1),
      abs_of_pos (by decide : (0:ℤ)<3)] at h
    have t : 3*|(i:ℤ)-(3*j+2)|≤9*((i:ℤ)+j+1) := by
      have : |(i:ℤ)-(3*j+2)|≤3*((i:ℤ)+j+1) := abs_le.mpr (by omega)
      omega
    have l : ((i:ℤ)+j+1)*((i+j).choose j:ℤ)=
        ((i+(j+1)).choose (j+1):ℤ)*((j:ℤ)+1) := by
      rw [←Nat.add_assoc]
      exact_mod_cast Nat.add_one_mul_choose_eq (i+j) j
    apply le_of_mul_le_mul_left _ (show (0:ℤ)<(j:ℤ)+1 by omega)
    rw [h]
    apply le_trans (mul_le_mul t ih (abs_nonneg _) (by positivity))
    exact le_of_eq (by linear_combination 9^j*9*l)

def weight (n j i : ℕ) : ℤ :=
  (-1)^(i+n)*(n.choose i:ℤ)*scale i j

def sheet (n j : ℕ) : ℤ[X] :=
  ∑ i ∈ range (n+1), C (weight n j i)*X^i

theorem sheet_coeff (n j i : ℕ) : (sheet n j).coeff i=weight n j i := by
  simp only [sheet,finsetSum_coeff,coeff_C_mul_X_pow,sum_ite_eq,mem_range]
  split
  · rfl
  next h => simp [weight,Nat.choose_eq_zero_of_lt (by omega : n< i)]

theorem sheet_deg (n j : ℕ) : (sheet n j).natDegree≤n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i h
  simp [sheet_coeff,weight,Nat.choose_eq_zero_of_lt h]

theorem sheet_base (n : ℕ) : sheet n 0=(X-1)^n := by
  unfold sheet
  rw [sub_pow]
  refine sum_congr rfl ?_
  intro i _
  simp only [weight,scale_zero,mul_one,map_mul,map_pow,map_neg,map_one,map_natCast,one_pow]
  ring

def S (j : ℕ) := sheet (3*j+1) j

def strip (j d : ℕ) : ℤ[X] :=
  ∑ i ∈ range (j+1), C ((S j).coeff (3*i+d))*X^i

def P (j : ℕ) := strip j 1
def Q (j : ℕ) := -(strip j 0)

theorem strip_coeff (j d i : ℕ) : (strip j d).coeff i=(S j).coeff (3*i+d) := by
  simp only [strip,finsetSum_coeff,coeff_C_mul_X_pow,sum_ite_eq,mem_range]
  split
  · rfl
  next h => exact (coeff_eq_zero_of_natDegree_lt ((sheet_deg (3*j+1) j).trans_lt
    (by omega : 3*j+1<3*i+d))).symm

theorem strip_deg (j d : ℕ) : (strip j d).natDegree≤j := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i h
  rw [strip_coeff]
  exact coeff_eq_zero_of_natDegree_lt ((sheet_deg _ _).trans_lt (by omega))

theorem S_eq (j : ℕ) : S j=X*expand ℤ 3 (P j)-expand ℤ 3 (Q j) := by
  unfold P Q
  ext i
  cases i with
  | zero => simp [strip_coeff,coeff_expand (by decide : 0<3)]
  | succ i =>
    rw [coeff_sub,coeff_X_mul,coeff_expand (by decide : 0<3),
      coeff_expand (by decide : 0<3),coeff_neg,strip_coeff,strip_coeff]
    split_ifs with a b b
    · omega
    · rw [show 3*(i/3)+1=i+1 by omega,sub_zero]
    · rw [show 3*((i+1)/3)+0=i+1 by omega,zero_sub,neg_neg]
    rw [show i+1=3*(i/3)+2 by omega]
    by_cases l : i/3<j
    · simp [S,sheet_coeff,weight,hole l]
    rw [sub_zero]
    exact coeff_eq_zero_of_natDegree_lt ((sheet_deg _ _).trans_lt (by omega))

#print axioms scale_bound
#print axioms S_eq

end Pad

end Poly

section Contact

namespace Pad
open Polynomial

def real (p : ℤ[X]) : ℝ[X] := p.map (Int.castRingHom ℝ)

theorem real_coeff (p : ℤ[X]) (i : ℕ) :
    (real p).coeff i=(p.coeff i:ℝ) := by simp [real]

theorem real_eval (p : ℤ[X]) (x : ℝ) : eval x (real p)=aeval x p := by
  rw [real,eval_map,aeval_def]
  rfl

theorem step_sheet (n j : ℕ) :
    C ((j:ℝ)+1)*real (sheet n (j+1))=
      C 3*(X*derivative (real (sheet n j))-C ((3*j+2:ℕ):ℝ)*real (sheet n j)) := by
  ext i
  rw [coeff_C_mul,coeff_C_mul,IX.Cone.euler_coeff,real_coeff,real_coeff,sheet_coeff,sheet_coeff]
  unfold weight
  have h := congrArg (Int.cast (R:=ℝ)) (scale_next i j)
  push_cast at h ⊢
  linear_combination (-1:ℝ)^(i+n)*(n.choose i:ℝ)*h

theorem contact_sheet (j t n : ℕ) (h : n=j+t) :
    (X-C (1:ℝ))^t ∣ real (sheet n j) := by
  induction j generalizing t with
  | zero =>
    subst n
    simp [real,sheet_base]
  | succ j ih =>
    have e := IX.Cone.euler_dvd (ih (t+1) (by omega)) (3*j+2)
    have l := dvd_mul_of_dvd_right e (C (3:ℝ))
    rw [←step_sheet] at l
    have k := dvd_mul_of_dvd_right l (C ((j:ℝ)+1)⁻¹)
    rwa [←mul_assoc,←map_mul,inv_mul_cancel₀ (by positivity : (j:ℝ)+1≠0),
      map_one,one_mul] at k

theorem contact (j : ℕ) : (X-C (1:ℝ))^(2*j+1)∣real (S j) :=
  contact_sheet j _ _ (by omega)

theorem real_S (j : ℕ) :
    real (S j)=X*expand ℝ 3 (real (P j))-expand ℝ 3 (real (Q j)) := by
  unfold real
  rw [S_eq,Polynomial.map_sub,Polynomial.map_mul,map_X,map_expand,map_expand]

theorem scale0_ne (j : ℕ) : scale 0 j≠0 ∧ scale 1 j≠0 := by
  induction j with
  | zero => simp [scale_zero]
  | succ j ih =>
    have u (i : ℕ) (l : i≤1) (w : scale i j≠0) : scale i (j+1)≠0 := by
      intro y
      have e := scale_next i j
      rw [y,mul_zero] at e
      exact mul_ne_zero (mul_ne_zero (by decide : (3:ℤ)≠0) (by omega)) w e.symm
    exact ⟨u 0 (by decide) ih.1,u 1 (by decide) ih.2⟩

theorem lead_ne (j : ℕ) :
    (P j).coeff 0*(Q (j+1)).coeff 0 ≠ (P (j+1)).coeff 0*(Q j).coeff 0 := by
  have d : ((3:ℤ)*j+1)*scale 1 j*scale 0 (j+1) ≠
      (3*((j:ℤ)+1)+1)*scale 1 (j+1)*scale 0 j := by
    intro h
    obtain ⟨a,b⟩ := scale0_ne j
    apply mul_ne_zero (mul_ne_zero (by decide : (6:ℤ)≠0)
      (by omega : (3:ℤ)*j+1≠0)) (mul_ne_zero a b)
    have u := scale_next 0 j
    have v := scale_next 1 j
    push_cast at u v
    linear_combination ((j:ℤ)+1)*h-(3*(j:ℤ)+1)*scale 1 j*u+
      (3*((j:ℤ)+1)+1)*scale 0 j*v
  simp only [P,Q,coeff_neg,strip_coeff,S,sheet_coeff,weight,Nat.mul_zero,
    Nat.zero_add,Nat.choose_one_right,Nat.choose_zero_right]
  push_cast
  simp only [pow_add,pow_one,mul_add,mul_one]
  intro h
  apply d
  apply mul_left_cancel₀ (by positivity : ((-1:ℤ)^(3*j))^2≠0)
  linear_combination -h

#print axioms contact
#print axioms lead_ne

end Pad

end Contact

end ThreeCubesResearch.Bridge.Catalan
end
