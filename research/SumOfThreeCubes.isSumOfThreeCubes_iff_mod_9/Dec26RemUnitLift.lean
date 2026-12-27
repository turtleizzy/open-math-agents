import Dec26RemChart
import Dec26RemUnitSeed

/-! Integer denominator at levels prime to three. -/
namespace ThreeCubesResearch.CuspRem
open Polynomial

theorem branch_dvd {n : ℤ} {A B C₀ Z D : ℤ[X]} (e : ℤ[X])
    (hZ : second (C (4*n)) A B C₀ X= -12*Z)
    (hD : third (C (4*n)) A B C₀ X=36*D) :
    X^3-C (4*n) ∣ 3*X*(D+e*(X^3-C (4*n)))^2+4*Z^3 := by
  apply cancel_constant (monic_X_pow_sub_C _ (by decide))
  obtain ⟨l,hl⟩ := cusp (C (4*n)) A B C₀ X (216*e)
  rw [hZ,hD] at hl
  exact ⟨l,by linear_combination hl⟩

namespace UnitLevel
variable {n L s z d e x y F k w t u b c : ℤ}

theorem correction (hn : ¬3∣n) (hL : n^2=1+3*L) (hF : F=s^3-4*n)
    (hc : IsCoprime F (6*s)) (hz : z=F*k-3*s*t^2) (hd : d= -F*w-2*t*z) :
    ∃ u b c e : ℤ, Z n L u b c s=z ∧ D n L u b c s+e*F=d := by
  obtain ⟨u,b,c,g,hp,hv⟩ := seed hn hL hF hc hz
  have ht : F∣d-D n L u b c s := by
    have h36 : IsCoprime F 36 := by simpa using hc.of_mul_right_left.pow_right (n:=2)
    apply h36.dvd_of_dvd_mul_left
    rw [mul_sub,←third_scale u b c s hL]
    obtain ⟨l,hl⟩ := third_rem (4*n) (2*(3*u-c)) (n*c+3*b) c s
    rw [←hF,hv] at hl
    refine ⟨l-36*w-72*t*k-s*g*((6*t+F*g)^2+(6*t+F*g)*(6*t)+(6*t)^2),?_⟩
    linear_combination 36*hd+hl-72*t*hz
  obtain ⟨e,he⟩ := ht
  exact ⟨u,b,c,e,hp,by linear_combination -he⟩

theorem make_chart (hL : n^2=1+3*L)
    (hp : Z n L u b c s=z) (hq : D n L u b c s+e*(s^3-4*n)=d) :
    ∃ D₀ Z₀ R, Chart n D₀ Z₀ R ∧ D₀.eval s=d ∧ Z₀.eval s=z := by
  let D₁ := D (C n) (C L) (C u) (C b) (C c) X
  let D₀ := D₁+C e*(X^3-C (4*n))
  let Z₀ := Z (C n) (C L) (C u) (C b) (C c) X
  have hC : (C n:ℤ[X])^2=1+3*C L := by
    rw [←map_pow,hL]
    simp
  have h₄ : (C (4*n):ℤ[X])=4*C n := by simp
  have hl : X^3-C (4*n) ∣ 3*X*D₀^2+4*Z₀^3 := by
    apply branch_dvd (A:=2*(3*C u-C c)) (B:=C n*C c+3*C b) (C₀:=C c) (C e)
    · rw [h₄]
      exact second_scale _ _ _ _ hC
    · rw [h₄]
      exact third_scale _ _ _ _ hC
  have hd : 2∣D₀.eval 0 := by
    unfold D₀ D₁ D
    simp only [eval_add,eval_sub,eval_X,eval_C,eval_mul,eval_pow,eval_ofNat]
    refine ⟨L*c^3*n+3*L*c^2*n*u+18*L*c*u*b+c^3*n-3*c^2*n*u+
      6*c*n*u^2-3*c*n*b^2+6*c*u*b+9*n*u*b^2-2*e*n,by ring⟩
  obtain ⟨R,hr⟩ := chart_exists (by unfold D₀ D₁ D; compute_degree!)
    (by unfold Z₀ Z; compute_degree!) hd hl
  refine ⟨D₀,Z₀,R,hr,?_,?_⟩
  · simpa only [D₀,D₁,D,eval_add,eval_sub,eval_X,eval_C,eval_mul,eval_pow,eval_ofNat]
      using hq
  · simpa only [Z₀,Z,eval_add,eval_sub,eval_X,eval_C,eval_mul,eval_pow,eval_ofNat,eval_neg]
      using hp

#print axioms correction
#print axioms make_chart

end UnitLevel
end ThreeCubesResearch.CuspRem
