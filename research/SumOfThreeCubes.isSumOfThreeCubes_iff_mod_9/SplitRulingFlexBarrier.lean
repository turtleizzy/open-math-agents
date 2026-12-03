import SplitMidpointRuling
import SmoothPrimeCancellationMass

/-! Rational-flex rulings of the split midpoint quadric, and the pair-sum
coordinates used for the real cusp in the height count. -/
namespace ThreeCubesResearch.SplitRulingFlexBarrier
open SplitMidpointRuling

theorem dual_factor {R : Type*} [CommRing R] (a b c d : R) :
    dual a b (-a-b) d d (-c)=c*(2*(a+b)^2*d+((a+b)^2+a*b)*c) := by
  unfold dual;ring

theorem level {R : Type*} [CommRing R] (a b v t : R) :
    (-(a+b)^2*t+v)^3+(-(a+b)^2*t-v)^3+(((a+b)^2+a*b)*t)^3 =
      -t*((2*(a+b)^6-((a+b)^2+a*b)^3)*t^2+6*(a+b)^2*v^2) := by ring

theorem lower (a b : ℝ) :
    3*(a+b)^6 ≤ 64*(2*(a+b)^6-((a+b)^2+a*b)^3) := by
  have z : 4*((a+b)^2+a*b)≤5*(a+b)^2 := by nlinarith [sq_nonneg (a-b)]
  have h := (Odd.strictMono_pow (show Odd 3 by decide) |>.monotone z)
  nlinarith only [h]

theorem step_factor {R : Type*} [CommRing R] (a b t v h : R) :
    let s:=a+b
    let x:= -s^2*t+v
    let y:= -s^2*t-v
    let z:=(s^2+a*b)*t
    (x+h*a)^3+(y+h*b)^3+(z-h*s)^3-(x^3+y^3+z^3)=
      -3*s*h*(b*h-v-b*(a+2*b)*t)*(a*h+v-a*(2*a+b)*t) := by
  dsimp;ring

theorem pair_sum {R : Type*} [CommRing R] (x y : R) :
    4*(x^3+y^3)=(x+y)*((x+y)^2+3*(x-y)^2) := by ring

theorem fixed_ruling {R : Type*} [CommRing R] (v t : R) :
    (4*t+v)^3+(4*t-v)^3+(-5*t)^3=3*t*(t^2+8*v^2) := by ring

theorem pair_size (x y : ℝ) :
    |x+y|^3 ≤ 4*|x^3+y^3| := by
  have eq := congrArg abs (pair_sum x y)
  have nn : 0≤(x+y)^2+3*(x-y)^2 := by positivity
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4),abs_mul,abs_of_nonneg nn] at eq
  calc
    _ = |x+y| * (x+y)^2 := by rw [pow_succ,sq_abs,mul_comm]
    _ ≤ |x+y| * ((x+y)^2+3*(x-y)^2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x-y)]) (abs_nonneg _)
    _ = _ := eq.symm

theorem opposite (q A z : ℝ) (qa : q≤5/4) (opp : z*A<0) :
    2*|z| ≤ (5/4)*|A|+|q*A+2*z| := by
  rcases mul_neg_iff.mp opp with ⟨zp,an⟩|⟨zn,ap⟩
  · rw [abs_of_pos zp,abs_of_neg an]
    linarith [le_abs_self (q*A+2*z),mul_le_mul_of_nonpos_right qa an.le]
  · rw [abs_of_neg zn,abs_of_pos ap]
    linarith [neg_le_abs (q*A+2*z),mul_le_mul_of_nonneg_right qa ap.le]

theorem normalized_near (a b x y z : ℝ) (s : a+b≠0) (opp : z*(x+y)<0)
    (near : abs ((((a+b)^2+a*b)/(a+b)^2)*(x+y)+2*z) < |z|/100) :
    (((199/125:ℝ)^3/4)-1)*|z|^3 ≤ |x^3+y^3+z^3| := by
  have sp : 0<(a+b)^2 := sq_pos_of_ne_zero s
  have qa : ((a+b)^2+a*b)/(a+b)^2≤(5:ℝ)/4 := by
    apply (div_le_iff₀ sp).2;nlinarith [sq_nonneg (a-b)]
  have d : (199/125:ℝ)*|z| ≤ |x+y| := by linarith [opposite _ _ _ qa opp]
  have cub := (Odd.strictMono_pow (show Odd 3 by decide) |>.monotone d)
  have tri : |x^3+y^3| ≤ |x^3+y^3+z^3|+|z|^3 := by
    have h := abs_add_le (x^3+y^3+z^3) (-(z^3))
    rw [abs_neg,abs_pow z 3,show x^3+y^3+z^3+ -(z^3)=x^3+y^3 by ring] at h
    exact h
  rw [mul_pow] at cub
  nlinarith [pair_size x y]

open CancellationCounts SmoothPrimeCancellation in
theorem ramified_count {p : ℕ} [Fact p.Prime] (notThree : p≠3) {n : ℤ}
    (lo : (p:ℤ)∣n) (hi : ¬(p:ℤ)^2∣n) :
    count (p^2) n=p^2*primitiveRows p 0 := by
  have h := all_rows notThree 1 n
  simp only [pow_one,←pow_two] at h
  have zero : rowCount (0:V p) p n=0 := by
    unfold rowCount;apply Finset.sum_eq_zero;intro a _
    apply if_neg;intro e
    have hmod : (p:ℤ)^3*sumCubes (fun i => (a i).val) ≡ n [ZMOD (p:ℤ)^2] := by
      convert e using 1
      · ring
      · simp [sumCubes,Fin.sum_univ_three];ring
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.1 hmod
    apply hi;use k+p*sumCubes (fun i => (a i).val)
    linear_combination hk
  have base : n ≡ 0 [ZMOD (p:ℤ)] := by
    apply Int.modEq_iff_dvd.2;simpa using lo
  rw [zero,zero_add,primitiveRows_congr base] at h
  exact h

#print axioms ramified_count
#print axioms normalized_near
#print axioms dual_factor
#print axioms level
#print axioms lower
#print axioms step_factor
#print axioms pair_sum
#print axioms fixed_ruling
end ThreeCubesResearch.SplitRulingFlexBarrier
