import Dec26RemUnitLift

/-! Integral coefficients at levels divisible by nine. -/
namespace ThreeCubesResearch.CuspRem
open Polynomial

section
variable {R : Type*} [CommRing R]

def divided (j a b c t : R) : R :=
  18*j*(6*j*b*c^2+6*a^2*c+a*b^2)+
  t*(36*j^2*c^3+36*j*a*b*c+j*b^3+6*a^3)+
  t^2*(18*j*a*c^2+3*j*b^2*c+3*a^2*b)

theorem triple (j a b c t : R) : Q (3*j) a b c t=3*divided j a b c t := by
  unfold Q divided
  ring
end

variable {n j s F v k w z d a b c e : ℤ}

theorem nine_chart (hn : n=9*j) (hp : P (3*j) a b c s=z)
    (hq : divided j a b c s+e*(s^3-4*n)=d) :
    ∃ D Z R, Chart n D Z R ∧ D.eval s=d ∧ Z.eval s=z := by
  let D₁ := divided (C j) (C a) (C b) (C c) X
  let D := D₁+C e*(X^3-C (4*n))
  let Z := P (3*C j) (C a) (C b) (C c) X
  have hC : (C (4*n):ℤ[X])=12*(3*C j) := by rw [hn]; simp; ring
  have hl : X^3-C (4*n) ∣ 3*X*D^2+4*Z^3 := by
    apply branch_dvd (A:=6*C a) (B:=C b) (C₀:=C c) (C e)
    · rw [hC]
      exact second_scale ..
    · rw [hC,third_scale,triple]
      unfold D₁
      ring
  have hd : 2∣D.eval 0 := by
    unfold D D₁ divided
    simp only [eval_add,eval_sub,eval_X,eval_C,eval_mul,eval_pow,eval_ofNat]
    exact ⟨9*j*(6*j*b*c^2+6*a^2*c+a*b^2)-2*e*n,by ring⟩
  obtain ⟨R,hr⟩ := chart_exists (by unfold D D₁ divided; compute_degree!)
    (by unfold Z P; compute_degree!) hd hl
  refine ⟨D,Z,R,hr,?_,?_⟩
  · simpa only [D,D₁,divided,eval_add,eval_sub,eval_X,eval_C,eval_mul,eval_pow,eval_ofNat]
      using hq
  · simpa only [Z,P,eval_add,eval_sub,eval_X,eval_C,eval_mul,eval_pow,eval_ofNat,eval_neg]
      using hp

theorem nine_from (hn : n=9*j) (hF : F=s^3-4*n) (hc : IsCoprime F (6*s))
    (hz : z=F*k-3*s*v^2) (hd : d= -F*w-2*v*z) :
    ∃ D Z R, Chart n D Z R ∧ D.eval s=d ∧ Z.eval s=z := by
  have hf' : F=s^3-12*(3*j) := by rw [hF,hn]; ring
  obtain ⟨a,b,c,e,_,hp,hq⟩ := correction hf' hc hz hd
  rw [triple] at hq
  have h3 : ¬3∣F := fun h => Int.prime_three.not_isUnit
    (hc.isUnit_of_dvd' h ⟨2*s,by ring⟩)
  have hv : 3∣e*F := ⟨d-divided j a b c s,by linear_combination hq⟩
  obtain ⟨m,rfl⟩ := (Int.prime_three.dvd_mul.mp hv).resolve_right h3
  apply nine_chart (e:=m) hn hp
  rw [←hF]
  apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
  linear_combination hq

#print axioms nine_from

end ThreeCubesResearch.CuspRem
