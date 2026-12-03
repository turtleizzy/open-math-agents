module

public import PureTraceThirdArithmetic
import Mathlib.Tactic

namespace ThreeCubesResearch.PureTraceThird

@[expose] public def polar (u w : ℚ) := -9*u*(w^2-9*u^2)

/-- On Y²=X³-3H², the standard x-coordinate of [3] is the ratio of the
right side below to 9X²(X³-12H²)². This predicate clears its denominator. -/
@[expose] public def TripleX (h x target : ℚ) : Prop :=
  9*target*x^2*(x^3-12*h^2)^2=(x^3-12*h^2)^3+324*h^2*x^6

private def cubes (x : ℚ) : Prop := ∃ r : ℚ, r^3=x

private theorem first_isogeny (h x y : ℚ) (hx : x≠0) (fy : y^2=x^3-3*h^2) :
    let X := (x^3-12*h^2)/x^2
    let Y := y*(x^3+24*h^2)/x^3
    Y^2=X^3+81*h^2 ∧ cubes (Y-9*h) ∧ cubes (Y+9*h) := by
  dsimp only
  refine ⟨?_,⟨(y-3*h)/x,?_⟩,⟨(y+3*h)/x,?_⟩⟩
  · field_simp
    linear_combination (x^3+24*h^2)^2*fy
  · field_simp
    linear_combination (y-9*h)*fy
  · field_simp
    linear_combination (y+9*h)*fy

private theorem either_sign {Y S H : ℚ} (hy : Y^2=S^2)
    (hm : cubes (Y-H)) (hp : cubes (Y+H)) : cubes (S-H) ∧ cubes (S+H) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with he|he
  · exact he ▸ And.intro hm hp
  · obtain ⟨a,ha⟩ := hm
    obtain ⟨b,hb⟩ := hp
    rw [he] at ha hb
    exact ⟨⟨-b,by linear_combination -hb⟩,⟨-a,by linear_combination -ha⟩⟩

private theorem alternatives (U w x y : ℚ) (h : polar U w ≠ 0)
    (fy : y^2=x^3-3*(polar U w)^2) (fx : TripleX (polar U w) x (w^2+27*U^2)) :
    cubes (-972*U^2*(w+3*U)) ∨ cubes (-972*U^2*(w-3*U)) ∨
      cubes (27*(w-3*U)*(w+3*U)^2) := by
  set H := polar U w with he
  have hx : x≠0 := by
    intro hz
    simp only [TripleX,hz] at fx
    have : H^6=0 := by nlinarith only [fx]
    exact h (pow_eq_zero_iff (by decide : 6≠0) |>.mp this)
  let X := (x^3-12*H^2)/x^2
  let Y := y*(x^3+24*H^2)/x^3
  obtain ⟨fy',hm,hp⟩ := first_isogeny H x y hx fy
  change Y^2=X^3+81*H^2 at fy'
  have fx' : X^3-9*(w^2+27*U^2)*X^2+324*H^2=0 := by
    dsimp [X]
    field_simp
    unfold TripleX at fx
    linear_combination -fx
  have factor : (X-54*U*(w+3*U))*(X-54*U*(3*U-w))*(X-9*(w^2-9*U^2))=0 := by
    rw [he] at fx'
    unfold polar at fx'
    linear_combination fx'
  simp only [mul_eq_zero,sub_eq_zero] at factor
  rcases factor with (q|q)|q
  · let S := -81*U*(w+3*U)*(w+9*U)
    have hy : Y^2=S^2 := by rw [fy',q,he]; unfold S polar; ring
    obtain ⟨⟨r,hr⟩,_⟩ := either_sign hy hm hp
    left; refine ⟨r,?_⟩
    rw [hr,he]; unfold S polar; ring
  · let S := 81*U*(w-9*U)*(w-3*U)
    have hy : Y^2=S^2 := by rw [fy',q,he]; unfold S polar; ring
    obtain ⟨_,⟨r,hr⟩⟩ := either_sign hy hm hp
    right; left; refine ⟨r,?_⟩
    rw [hr,he]; unfold S polar; ring
  · let S := 27*w*(w-3*U)*(w+3*U)
    have hy : Y^2=S^2 := by rw [fy',q,he]; unfold S polar; ring
    obtain ⟨⟨r,hr⟩,_⟩ := either_sign hy hm hp
    right; right; refine ⟨r,?_⟩
    rw [hr,he]; unfold S polar; ring

/-- No rational point on the smooth rescaled trace curve has a third
multiple with the trace point's abscissa. This excludes both signs. -/
public theorem no_rational_third (u v : ℤ) (hu : u≠0) (hv : v≠0) (hc : IsCoprime u v)
    (hh : ¬(3:ℤ)∣2*u^3-v^3) :
    let U : ℚ := (u:ℚ)^3
    let w : ℚ := 2*(v:ℚ)^3+5*U
    ¬∃ x y : ℚ, y^2=x^3-3*(polar U w)^2 ∧ TripleX (polar U w) x (w^2+27*U^2) := by
  dsimp only
  have hₐ : u^3+v^3 ≠ 0 := by omega
  have hᵦ : 4*u^3+v^3 ≠ 0 := by omega
  have ua : (u:ℚ)≠0 := by exact_mod_cast hu
  have ra : (u:ℚ)^3+(v:ℚ)^3 ≠ 0 := by exact_mod_cast hₐ
  have rb : 4*(u:ℚ)^3+(v:ℚ)^3 ≠ 0 := by exact_mod_cast hᵦ
  have pol : polar ((u:ℚ)^3) (2*(v:ℚ)^3+5*(u:ℚ)^3) ≠ 0 := by
    unfold polar
    rw [show (2*(v:ℚ)^3+5*(u:ℚ)^3)^2-9*((u:ℚ)^3)^2 =
      4*((u:ℚ)^3+(v:ℚ)^3)*(4*(u:ℚ)^3+(v:ℚ)^3) by ring]
    positivity
  rintro ⟨x,y,fy,fx⟩
  rcases alternatives _ _ x y pol fy fx with ⟨q,eqn⟩|⟨q,eqn⟩|⟨q,eqn⟩
  · apply (no_cube_classes u v hu hv hc hh (-q/(6*(u:ℚ)^2))).1
    push_cast
    field_simp
    linear_combination -eqn
  · apply (no_cube_classes u v hu hv hc hh (-q/(6*(u:ℚ)^2))).2.1
    push_cast
    field_simp
    linear_combination -eqn
  · apply (no_cube_classes u v hu hv hc hh (q/(6*(4*(u:ℚ)^3+(v:ℚ)^3)))).2.2
    push_cast
    field_simp
    linear_combination eqn

#print axioms no_rational_third
end ThreeCubesResearch.PureTraceThird
