import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.NormNum

namespace ThreeCubesResearch.TangentBaseLocus

variable {K : Type*} [Field K] [CharZero K]

private theorem cross_sq {u v w a b c : K}
    (h0 : u^3+v^3+w^3=0) (h1 : u^2*a+v^2*b+w^2*c=0)
    (h2 : u*a^2+v*b^2+w*c^2=0) : v*w*(w*b-v*c)^2=0 := by
  linear_combination (v*b^2+w*c^2)*h0+(u^2*a-v^2*b-w^2*c)*h1-u^3*h2

/-- A tangent with direction (-b Y²-Z²,b X²,X²,0) can vanish only at
a zero direction or at a point at infinity with Y=bZ. -/
theorem degenerate {a b c d k : K} (hk : k≠0) (hk3 : k^3+1≠0)
    (hS : a^3+b^3+c^3=d^3) :
    let u := -k*b^2-c^2
    let v := k*a^2
    let w := a^2
    let f := u^3+v^3+w^3
    let m := u^2*a+v^2*b+w^2*c
    f*b-3*m*v=0 → f*c-3*m*w=0 → f*d=0 →
      (a=0 ∧ k*b^2+c^2=0) ∨ (d=0 ∧ b=k*c) := by
  intro u v w f m hb hc hd
  have vw : v=k*w := rfl
  by_cases hf : f=0
  · by_cases ha : a=0
    · left
      refine ⟨ha,?_⟩
      have hz : u^3=0 := by simpa [f,v,w,ha] using hf
      have hu : u=0 := (pow_eq_zero_iff (by decide)).mp hz
      dsimp [u] at hu
      linear_combination -hu
    · have hw : w≠0 := pow_ne_zero _ ha
      have hv : v≠0 := mul_ne_zero hk hw
      have hm : m=0 := by
        rw [hf,zero_mul,zero_sub,neg_eq_zero] at hc
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hw)).resolve_left (by norm_num)
      have htan : u*a^2+v*b^2+w*c^2=0 := by dsimp [u,v,w]; ring
      have hbc := cross_sq hf hm htan
      have qbc : w*b-v*c=0 :=
        (pow_eq_zero_iff (by decide)).mp ((mul_eq_zero.mp hbc).resolve_left (mul_ne_zero hv hw))
      have hbk : b=k*c := by
        apply (mul_left_cancel₀ hw)
        rw [vw] at qbc
        linear_combination qbc
      right
      refine ⟨?_,hbk⟩
      by_cases hu : u=0
      · have hf' : u^3+v^3+w^3=0 := hf
        rw [hu,vw] at hf'
        have e : (k^3+1)*w^3=0 := by linear_combination hf'
        exact ((mul_ne_zero hk3 (pow_ne_zero _ hw)) e).elim
      · have hca := cross_sq (u:=v) (v:=u) (w:=w)
          (a:=b) (b:=a) (c:=c) (by linear_combination hf) (by linear_combination hm)
          (by linear_combination htan)
        have qca : w*a-u*c=0 :=
          (pow_eq_zero_iff (by decide)).mp ((mul_eq_zero.mp hca).resolve_left (mul_ne_zero hu hw))
        have hpow : w^3*d^3=0 := by
          linear_combination -w^3*hS+c^3*hf+
            ((w*a)^2+w*a*(u*c)+(u*c)^2)*qca+
            ((w*b)^2+w*b*(v*c)+(v*c)^2)*qbc
        exact (pow_eq_zero_iff (by decide)).mp ((mul_eq_zero.mp hpow).resolve_left (pow_ne_zero _ hw))
  · right
    refine ⟨(mul_eq_zero.mp hd).resolve_left hf,?_⟩
    apply (mul_left_cancel₀ hf)
    rw [vw] at hb
    linear_combination hb-k*hc

#print axioms degenerate
end ThreeCubesResearch.TangentBaseLocus
