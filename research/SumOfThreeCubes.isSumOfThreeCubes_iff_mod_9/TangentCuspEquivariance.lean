module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace ThreeCubesResearch.TangentCuspEquivariance

public theorem no_scale_root (k : ℚ) : 2*k^3+3*k^2+1≠0 := by
  let a := k.num
  let b : ℤ := k.den
  have hb : (b:ℚ)≠0 := by dsimp [b]; exact_mod_cast k.den_nz
  have kr : (a:ℚ)/(b:ℚ)=k := by simpa [a,b] using k.num_div_den
  intro he
  rw [←kr] at he
  field_simp [hb] at he
  have clear : 2*a^3+3*a^2*b+b^3=0 := by
    exact_mod_cast (show 2*(a:ℚ)^3+3*(a:ℚ)^2*b+(b:ℚ)^3=0 by linear_combination he)
  have test : ∀ u v : ZMod 9, 2*u^3+3*u^2*v+v^3=0 → 3*u=0 ∧ 3*v=0 := by decide +kernel
  obtain ⟨ha,hb'⟩ := test a b (by simpa using congrArg (Int.castRingHom (ZMod 9)) clear)
  obtain ⟨s,t,bezout⟩ := (show IsCoprime a b from k.isCoprime_num_den)
  have e : (s:ZMod 9)*a+t*b=1 := by simpa using congrArg (Int.castRingHom (ZMod 9)) bezout
  have absurd : (3:ZMod 9)=0 := by linear_combination -3*e+s*ha+t*hb'
  exact (by decide : (3:ZMod 9)≠0) absurd

public theorem no_transverse_scales (A B k : ℚ) (ha : A≠0) (hb : B≠0)
    (hs : A+B≠0) (hd : A≠B)
    (h1 : 2*(A-B)^2*k^3=(2*A+B)*(A+2*B))
    (h2 : (A-B)^2*(2*A+B)*(A+2*B)*k=2*(A^2+A*B+B^2)^2) : False := by
  let D := (A-B)^2
  let P := (2*A+B)*(A+2*B)
  have hd' : D^2≠0 := pow_ne_zero _ (pow_ne_zero _ (sub_ne_zero.mpr hd))
  have hP : P=2*D*k^3 := h1.symm
  have eqn : 9*D*P*k=2*(P+D)^2 := by dsimp [P,D]; linear_combination 9*h2
  rw [hP] at eqn
  have squares : (2*k^3+1)^2=9*k^4 := by
    apply mul_left_cancel₀ hd'
    linear_combination -eqn/2
  have prod : ((k-1)^2*(2*k+1))*(2*k^3+3*k^2+1)=0 := by linear_combination squares
  have first := (mul_eq_zero.mp prod).resolve_right (no_scale_root k)
  rcases mul_eq_zero.mp first with left | right
  · have hk : k=1 := sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp left)
    rw [hk] at h1
    exact (mul_ne_zero ha hb) (by linear_combination -h1/9)
  · have hk : k= -1/2 := by linarith
    rw [hk] at h1
    exact (pow_ne_zero 2 hs) (by linear_combination -4*h1/9)

end ThreeCubesResearch.TangentCuspEquivariance
#print axioms ThreeCubesResearch.TangentCuspEquivariance.no_scale_root
#print axioms ThreeCubesResearch.TangentCuspEquivariance.no_transverse_scales
