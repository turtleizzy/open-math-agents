import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-! A sufficient and globally checkable scalar test for removing a prime denominator
    from a tangent endpoint of an arbitrary rational three-cube source. -/
namespace ThreeCubesResearch.PrimeTangentCancellation

theorem neighbor_identities (A B C a b c p n r : ℤ)
    (source : A^3+B^3+C^3=n*p^3)
    (lin : A^2*a+B^2*b+C^2*c= -r*n*p^2) :
    let u := A*a^2+B*b^2+C*c^2
    let w := a^3+b^3+c^3
    let l := r*A+p*a
    let m := r*B+p*b
    let k := r*C+p*c
    A^2*l+B^2*m+C^2*k=0 ∧
    l^3+m^3+k^3=p^2*(3*r*u+p*(w-2*r^3*n)) ∧
    A*l^2+B*m^2+C*k^2=p^2*(u-r^2*n*p) := by
  dsimp
  constructor
  · linear_combination r*source+p*lin
  constructor
  · linear_combination r^3*source+3*r^2*p*lin
  · linear_combination r^2*source+2*r*p*lin

theorem reflection {A B C x y z u v w p n j : ℤ} (pne : p≠0)
    (source : A^3+B^3+C^3=n*p^3)
    (tangent : A^2*u+B^2*v+C^2*w=0)
    (factor : j*(u^3+v^3+w^3)=3*(A*u^2+B*v^2+C*w^2))
    (hx : p*x=A-j*u) (hy : p*y=B-j*v) (hz : p*z=C-j*w) :
    x^3+y^3+z^3=n := by
  have iden : (A-j*u)^3+(B-j*v)^3+(C-j*w)^3=n*p^3 := by
    linear_combination source-3*j*tangent-j^2*factor
  rw [←hx,←hy,←hz] at iden
  apply mul_left_cancel₀ (pow_ne_zero 3 pne)
  linear_combination iden

theorem scalar_congruence {p n r U W L j : ℤ} (cop : IsCoprime p L)
    (hl : L=3*r*U+p*(W-2*r^3*n))
    (hj : j*L=3*(U-r^2*n*p)) : p ∣ 1-r*j := by
  obtain ⟨a,b,bez⟩ := cop
  refine ⟨a*(1-r*j)+b*(W+r^3*n),?_⟩
  linear_combination -(1-r*j)*bez + b*hl - b*r*hj

theorem cancel {p n r A B C a b c L : ℤ} (pne : p≠0)
    (source : A^3+B^3+C^3=n*p^3)
    (lin : A^2*a+B^2*b+C^2*c= -r*n*p^2)
    (lval : L=3*r*(A*a^2+B*b^2+C*c^2)+p*(a^3+b^3+c^3-2*r^3*n))
    (cop : IsCoprime p L)
    (div : L ∣ 3*(A*a^2+B*b^2+C*c^2-r^2*n*p)) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n := by
  obtain ⟨j,hj⟩ := div
  have hji : j*L=3*(A*a^2+B*b^2+C*c^2-r^2*n*p) := by rw [hj,mul_comm]
  obtain ⟨t,ht⟩ := scalar_congruence cop lval hji
  obtain ⟨e,f,g⟩ := neighbor_identities A B C a b c p n r source lin
  refine ⟨t*A-j*a,t*B-j*b,t*C-j*c,reflection (j := j) pne source e ?_ ?_ ?_ ?_⟩
  · rw [f,g,←lval]
    linear_combination p^2*hji
  · linear_combination -A*ht
  · linear_combination -B*ht
  · linear_combination -C*ht

private theorem three_nine : ∀ a b c : ZMod 9,
    a^3+b^3+c^3=0 → 3*a*b*c=0 := by decide

private theorem three_polar : ∀ A B C a b c : ZMod 3,
    A*B*C=0 → A^3+B^3+C^3=0 → A^2*a+B^2*b+C^2*c=0 →
    a^3+b^3+c^3=0 → A*a^2+B*b^2+C*c^2=0 := by decide

theorem ramified_polar {A B C a b c : ℤ}
    (hs : (9:ℤ)∣A^3+B^3+C^3) (ht : (3:ℤ)∣A^2*a+B^2*b+C^2*c)
    (hf : (3:ℤ)∣a^3+b^3+c^3) : (3:ℤ)∣A*a^2+B*b^2+C*c^2 := by
  have hs3 : (3:ℤ)∣A^3+B^3+C^3 := dvd_trans (by decide : (3:ℤ)∣9) hs
  have hz9 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr hs
  push_cast at hz9
  have hABC9 := three_nine _ _ _ hz9
  have habc : (9:ℤ) ∣ 3*A*B*C := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
    (by push_cast; exact hABC9)
  obtain ⟨l,hl⟩ := habc
  have hz3 (m : ℤ) := ZMod.intCast_zmod_eq_zero_iff_dvd m 3
  have z0 := (hz3 _).mpr (show (3:ℤ)∣A*B*C from ⟨l,by linarith only [hl]⟩)
  have z1 := (hz3 _).mpr hs3
  have z2 := (hz3 _).mpr ht
  have z3 := (hz3 _).mpr hf
  apply (hz3 _).mp
  push_cast at *
  exact three_polar _ _ _ _ _ _ z0 z1 z2 z3

#print axioms neighbor_identities
#print axioms reflection
#print axioms scalar_congruence
#print axioms cancel
#print axioms ramified_polar
end ThreeCubesResearch.PrimeTangentCancellation
