import Dec30CBCatalanPolynomial

/-! Independence, exponential heights, and the real branch near one. -/

noncomputable section
namespace ThreeCubesResearch.Bridge.Catalan

open NX.Toric
open scoped Classical

set_option maxHeartbeats 2500000

section Adj

namespace Pad
open Polynomial

theorem remove_expand {D : ℝ[X]} {h : ℕ}
    (v : (X-C (1:ℝ))^h∣expand ℝ 3 D) : (X-C (1:ℝ))^h∣D := by
  induction h generalizing D with
  | zero => simp
  | succ h ih =>
    have l := dvd_iff_isRoot.mp ((dvd_pow_self _ (by omega : h+1≠0)).trans v)
    rw [IsRoot.def,expand_eval,one_pow] at l
    obtain ⟨M,e⟩ := dvd_iff_isRoot.mpr (show D.IsRoot 1 from l)
    have u : IsCoprime (X-C (1:ℝ)) (X^2+X+1) := by
      let c := C ((3:ℝ)⁻¹)
      have w : c*3=1 := by
        rw [show (3:ℝ[X])=C (3:ℝ) by rw [map_ofNat]]
        unfold c
        rw [←map_mul,inv_mul_cancel₀ (by norm_num : (3:ℝ)≠0),map_one]
      exact ⟨-c*(X+2),c,by rw [map_one];linear_combination w⟩
    rw [e,map_mul,map_sub,expand_X,expand_C,
      show (X:ℝ[X])^3-C 1=(X-C 1)*(X^2+X+1) by rw [map_one];ring, pow_succ',mul_assoc] at v
    have t := (mul_dvd_mul_iff_left (X_sub_C_ne_zero (1:ℝ))).mp v
    have y := ih (u.pow_left.dvd_of_dvd_mul_left t)
    rw [e,pow_succ']
    exact mul_dvd_mul (dvd_refl _) y

def determinant (j : ℕ) : ℝ[X] :=
  real (P j)*real (Q (j+1))-real (P (j+1))*real (Q j)

theorem determinant_nonzero (j : ℕ) : determinant j≠0 := by
  intro e
  have l := congrArg (eval 0) e
  unfold determinant at l
  rw [eval_sub,eval_mul,eval_mul,eval_zero,←coeff_zero_eq_eval_zero,
    ←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero,
    real_coeff,real_coeff,real_coeff,real_coeff,sub_eq_zero] at l
  exact lead_ne j (by exact_mod_cast l)

theorem determinant_deg (j : ℕ) : (determinant j).natDegree≤2*j+1 := by
  have y (i) : (real (P i)).natDegree≤ i := natDegree_map_le.trans (strip_deg _ _)
  have z (i) : (real (Q i)).natDegree≤ i := by
    apply natDegree_map_le.trans
    rw [Q,natDegree_neg]
    exact strip_deg _ _
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_)
    (natDegree_mul_le.trans ?_))
  · have := y j
    have := z (j+1)
    omega
  have := y (j+1)
  have := z j
  omega

theorem determinant_dvd (j : ℕ) : (X-C (1:ℝ))^(2*j+1)∣determinant j := by
  apply remove_expand
  have h := contact j
  have g := (pow_dvd_pow _ (by omega : 2*j+1≤2*(j+1)+1)).trans (contact (j+1))
  have y := dvd_sub (dvd_mul_of_dvd_left h (expand ℝ 3 (real (P (j+1)))))
    (dvd_mul_of_dvd_left g (expand ℝ 3 (real (P j))))
  rw [real_S,real_S] at y
  rw [determinant,map_sub,map_mul,map_mul]
  convert y using 1
  ring

theorem adjacent (j : ℕ) {b : ℝ} (v : b≠1) :
    aeval b (P j)*aeval b (Q (j+1))≠aeval b (P (j+1))*aeval b (Q j) := by
  obtain ⟨M,e⟩ := determinant_dvd j
  have m : M≠0 := by intro z;apply determinant_nonzero j;rw [e,z,mul_zero]
  have l := determinant_deg j
  rw [e,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) m,
    natDegree_pow,natDegree_X_sub_C,mul_one] at l
  have y := eq_C_of_natDegree_eq_zero (by omega : M.natDegree=0)
  have a : M.coeff 0≠0 := by intro q;apply m;rw [y,q,map_zero]
  have h : eval b (determinant j)≠0 := by
    rw [e,y,eval_mul,eval_pow,eval_sub,eval_X,eval_C,eval_C]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr v)) a
  rwa [determinant,eval_sub,eval_mul,eval_mul,real_eval,real_eval,real_eval,real_eval,
    sub_ne_zero] at h

#print axioms adjacent
end Pad

end Adj

section Height

namespace Pad
open Polynomial Finset

theorem S_height (j i : ℕ) : |(real (S j)).coeff i|≤ 2^(11*j+2) := by
  rw [real_coeff]
  by_cases t : i≤3*j+1
  · suffices h : |(S j).coeff i|≤2^(11*j+2) by exact_mod_cast h
    rw [S,sheet_coeff,weight,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_nonneg (by positivity : 0≤((3*j+1).choose i:ℤ))]
    have a : (((3*j+1).choose i):ℤ)≤2^(3*j+1) := by exact_mod_cast Nat.choose_le_two_pow _ _
    have b : (((i+j).choose j):ℤ)≤2^(i+j) := by exact_mod_cast Nat.choose_le_two_pow _ _
    apply le_trans (mul_le_mul a (scale_bound i j) (abs_nonneg _) (by positivity))
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
      (pow_le_pow_left₀ (by decide) (by decide : (9:ℤ)≤2^4) j)
      b (by positivity) (by positivity)) (by positivity))
    rw [←pow_mul,←pow_add,←pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)
  rw [S,coeff_eq_zero_of_natDegree_lt ((sheet_deg _ _).trans_lt
    (by omega : 3*j+1< i)),Int.cast_zero,abs_zero]
  positivity

theorem eval_bound {p : ℝ[X]} {d v : ℕ} {B x : ℝ} (h : p.natDegree≤d)
    (b : ∀ i, |p.coeff i|≤ B) (z : X^v∣p) (t : |x|≤2) :
    |eval x p|≤2^(2*d+1)*B*|x|^v := by
  have b0 : 0≤B := (abs_nonneg _).trans (b 0)
  have n : ((d+1:ℕ):ℝ)≤2^(d+1) := by
    exact_mod_cast (Nat.lt_pow_self (by decide : 1<2) (n:=d+1)).le
  rw [as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le h),eval_finsetSum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _i ∈ range (d+1), (2:ℝ)^d*B*|x|^v := by
      refine sum_le_sum ?_
      intro i l
      rw [eval_mul,eval_C,eval_pow,eval_X]
      rcases lt_or_ge i v with f|f
      · rw [X_pow_dvd_iff.mp z i f,zero_mul,abs_zero]
        positivity
      have y : |x|^(i-v)≤2^d := (pow_le_pow_left₀ (abs_nonneg _) t _).trans
        (pow_le_pow_right₀ (by norm_num) (by have := mem_range.mp l;omega))
      rw [abs_mul,abs_pow,show |x|^i=|x|^(i-v)*|x|^v by rw [←pow_add,Nat.sub_add_cancel f],
        ←mul_assoc,mul_comm _ (|x|^(i-v))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul y (b i) (abs_nonneg _) (by positivity))
        (by positivity)
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      apply le_trans (mul_le_mul_of_nonneg_right n (by positivity))
      exact le_of_eq (by ring)

theorem shifted_bound {p : ℝ[X]} {d : ℕ} {B : ℝ} (h : p.natDegree≤d)
    (b : ∀ i, |p.coeff i|≤ B) (k : ℕ) :
    |(taylor 1 p).coeff k|≤2^(3*d+1)*B := by
  have z : 0≤B := (abs_nonneg _).trans (b 0)
  have l : (hasseDeriv k p).natDegree≤d :=
    (natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans h)
  have g (i : ℕ) : |(hasseDeriv k p).coeff i|≤2^d*B := by
    rw [hasseDeriv_coeff]
    by_cases j : i+k≤d
    · rw [abs_mul,abs_of_nonneg (by positivity : 0≤((i+k).choose k:ℝ))]
      have t : ((i+k).choose k:ℝ)≤2^d := by
        exact_mod_cast (Nat.choose_le_two_pow (i+k) k).trans
          (Nat.pow_le_pow_right (by decide : 0<2) j)
      exact mul_le_mul t (b _) (abs_nonneg _) (by positivity)
    rw [coeff_eq_zero_of_natDegree_lt (h.trans_lt (lt_of_not_ge j)),mul_zero,abs_zero]
    positivity
  rw [taylor_coeff]
  apply le_trans (eval_bound l g (v:=0) (by simp) (by norm_num))
  exact le_of_eq (by ring)

theorem strip_bound (j d : ℕ) {x : ℝ} (t : |x|≤2) :
    |aeval x (strip j d)|≤2^(13*j+3) := by
  have e : (real (strip j d)).natDegree≤j := natDegree_map_le.trans (strip_deg _ _)
  have h (i : ℕ) : |(real (strip j d)).coeff i|≤2^(11*j+2) := by
    rw [real_coeff,strip_coeff,←real_coeff]
    exact S_height _ _
  rw [←real_eval]
  apply le_trans (eval_bound e h (v:=0) (by simp) t)
  exact le_of_eq (by ring)

theorem remainder_bound (j : ℕ) {x : ℝ} (t : |x-1|≤2) :
    |aeval x (S j)|≤2^(26*j+9)*|x-1|^(2*j+1) := by
  have e : (real (S j)).natDegree≤3*j+1 := natDegree_map_le.trans (sheet_deg _ _)
  have h := shifted_bound e (S_height j)
  have l : (taylor 1 (real (S j))).natDegree≤3*j+1 := by rw [natDegree_taylor];exact e
  have z : X^(2*j+1)∣taylor 1 (real (S j)) := X_sub_C_pow_dvd_iff.mp (contact j)
  have a := eval_bound l h z t
  rw [taylor_eval,sub_add_cancel,real_eval] at a
  apply le_trans a
  exact le_of_eq (by ring)

#print axioms strip_bound
#print axioms remainder_bound

end Pad

end Height

section Branch

namespace Pad
open Polynomial

def base : ℝ := 2^32
def price : ℝ := 2*base^2

theorem price_one : 1≤price := by norm_num [price,base]

structure Branch (T a b w : ℝ) : Prop where
  prod : a*b=T
  sum : a+b=1
  small : |T|≤1/64
  an : |a|≤2*|T|
  bn : |b|≤2
  wp : 1/2≤w
  cubed : w^3=b
  close : |w-1|≤2*|T|

variable {a b w T u K M : ℝ}

theorem branch (e : |T|≤1/64) : ∃ a b w, Branch T a b w := by
  obtain ⟨a,⟨l,r⟩,y⟩ := intermediate_value_Icc (f:=fun a : ℝ => a*(1-a))
    (a:= -1/4) (b:=1/4) (by norm_num) (by fun_prop) (show T∈_ from
      ⟨by linarith [neg_le_abs T],by linarith [le_abs_self T]⟩)
  let b := 1-a
  have f : a*b=T := y
  have g : |a|≤2*|T| := by
    rw [←f,abs_mul]
    have h : 1/2≤ |b| := by unfold b;linarith [le_abs_self (1-a)]
    nlinarith [abs_nonneg a]
  obtain ⟨w,⟨i,-⟩,h⟩ := intermediate_value_Icc (f:=fun x : ℝ => x^3)
    (a:=1/2) (b:=2) (by norm_num) (by fun_prop) (show b∈_ from
      ⟨by dsimp [b];linarith,by dsimp [b];linarith⟩)
  refine ⟨a,b,w,f,by unfold b;ring,e,g,by unfold b;rw [abs_le];constructor <;> linarith,
    i,h,?_⟩
  apply le_trans _ g
  rw [show a= -(w-1)*(w^2+w+1) by unfold b at h;linear_combination h,
    abs_mul,abs_neg]
  exact le_mul_of_one_le_right (abs_nonneg _) (le_trans
    (by nlinarith : 1≤w^2+w+1) (le_abs_self _))

theorem Branch.factor (h : Branch T a b w) (z : |u|≤2) :
    |u-w⁻¹|≤8*|1-u^3+T*u^6| := by
  have w0 : 0<w := by linarith [h.wp]
  have l : |a*u^3|≤1/2 := by
    rw [abs_mul,abs_pow]
    have f := mul_le_mul h.an (pow_le_pow_left₀ (abs_nonneg _) z 3)
      (by positivity) (by positivity)
    linarith [h.small]
  have g : 1/2≤ |1-a*u^3| := by linarith [le_abs_self (1-a*u^3),le_abs_self (a*u^3)]
  have i : 1/2≤ |1+u*w+(u*w)^2| :=
    le_trans (by nlinarith [sq_nonneg (u*w+1/2)] : 1/2≤1+u*w+(u*w)^2) (le_abs_self _)
  have s : 1-u^3+T*u^6=(w⁻¹-u)*(w*(1+u*w+(u*w)^2)*(1-a*u^3)) := by
    rw [show (w⁻¹-u)*(w*(1+u*w+(u*w)^2)*(1-a*u^3))=(1-w^3*u^3)*(1-a*u^3)
      by field_simp;ring,h.cubed]
    linear_combination u^3*h.sum-u^6*h.prod
  rw [s,abs_mul,abs_sub_comm w⁻¹,abs_mul,abs_mul,abs_of_pos w0]
  have f := mul_le_mul (mul_le_mul h.wp i (by norm_num) w0.le) g (by norm_num)
    (by positivity)
  linarith only [mul_le_mul_of_nonneg_left f (abs_nonneg (u-w⁻¹))]

theorem Branch.approx (h : Branch T a b w) (t : |T|=(M/K)^3) (j : ℕ) :
    Approx K M a b w⁻¹ base (P j) (Q j) j := by
  have a0 : |a|≤2 := by linarith [h.an,h.small]
  have z := strip_bound j 1 a0
  have y := strip_bound j 0 a0
  have d : 2^(13*j+5)≤base^(j+1) := by
    unfold base
    rw [←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨strip_deg _ _,by rw [Q,natDegree_neg];exact strip_deg _ _,?_,?_,?_⟩
  · rw [P,Q,map_neg,abs_neg]
    have e : (2:ℝ)^(13*j+5)=4*2^(13*j+3) := by ring
    linarith only [z,y,e,d,abs_nonneg (aeval a (strip j 1))]
  · rw [Q,map_neg,abs_neg]
    exact (strip_bound j 0 h.bn).trans ((pow_le_pow_right₀ (by norm_num)
      (by omega : 13*j+3≤13*j+5)).trans d)
  have w0 : 0<w := by linarith [h.wp]
  have f := remainder_bound j (x:=w) (by linarith [h.close,h.small])
  rw [S_eq,map_sub,map_mul,aeval_X,expand_aeval,expand_aeval,h.cubed] at f
  have a1 : |aeval b (P j)-aeval b (Q j)*w⁻¹|≤
      2*(2^(26*j+9)*(2*|T|)^(2*j+1)) := by
    have i := f.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) h.close _) (by positivity))
    rw [show w*aeval b (P j)-aeval b (Q j)=
      w*(aeval b (P j)-aeval b (Q j)*w⁻¹) by field_simp,
      abs_mul,abs_of_pos w0] at i
    linarith only [i,mul_le_mul_of_nonneg_right h.wp
      (abs_nonneg (aeval b (P j)-aeval b (Q j)*w⁻¹))]
  apply a1.trans
  rw [pow_mul (M/K) 3,←t,mul_pow,←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [show (2:ℝ)*2^(26*j+9)*2^(2*j+1)=2^(28*j+11) by ring,base,←pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

#print axioms branch
#print axioms Branch.factor
#print axioms Branch.approx
end Pad

end Branch

end ThreeCubesResearch.Bridge.Catalan
end
