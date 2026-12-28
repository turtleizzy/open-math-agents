import Mathlib

/-! An integral binary family from two unit triples on a conic. -/
namespace ThreeCubesResearch.IDPellUnit

structure Row (e t u v d : ℤ) : Prop where
  linear : e^2*d=3*t*(u+v)+1
  norm : u^2-u*v+v^2=3*e*t*d^2

variable {e t u v d a b c r : ℤ}

theorem transfer (h : Row e t u v d) (hc : a+b=3*c)
    (hr : r=e*(u+v)-9*t^2*d) :
    (3*e*u*a+r*(b-a))^3+(3*e*v*b+r*(a-b))^3+(-3*c-9*t*(a*u+b*v))^3=
      -27*(c^3+t*a*b*(a*u+b*v)) := by
  have hh : e^3*(u^2-u*v+v^2)=3*t*(3*t*(u+v)+1)^2 := by
    rw [h.norm, ← h.linear]
    ring
  have hc' : -3*c= -(a+b) := by omega
  have ht : -27*(c^3+t*a*b*(a*u+b*v))= -(a+b)^3-27*t*a*b*(a*u+b*v) := by
    rw [hc]
    ring
  rw [hc',ht,hr]
  linear_combination
    81*(a*u+b*v)*t^2*(a-b)*(a*u-2*a*v+2*b*u-b*v)*h.linear -
    243*(a*u+b*v)*t^3*(a-b)^2*h.norm +
    9*(a*u+b*v)*(a^2+a*b+b^2)*hh

theorem integral (h : Row e t u v d) (hc : a+b=3*c) :
    ∃ x y : ℤ, x+y=e*(a*u+b*v) ∧
      x^3+y^3+(-c-3*t*(a*u+b*v))^3= -(c^3+t*a*b*(a*u+b*v)) := by
  have hs : 3 ∣ u+v := by
    have hp : Prime (3 : ℤ) := by norm_num
    apply hp.dvd_of_dvd_pow (n := 2)
    refine ⟨e*t*d^2+u*v,?_⟩
    linear_combination h.norm
  obtain ⟨s,hs⟩ := hs
  let r := e*s-3*t^2*d
  have hr : 3*r=e*(u+v)-9*t^2*d := by
    rw [hs]
    unfold r
    ring
  refine ⟨e*u*a+r*(b-a),e*v*b+r*(a-b),by ring,?_⟩
  apply mul_left_cancel₀ (show (27 : ℤ)≠0 by norm_num)
  linear_combination transfer h hc hr

theorem hesse (hc : a+b=3*c) (u v t : ℤ) :
    a^3+b^3-9*(-c-3*t*(a*u+b*v))*a*b = 27*(c^3+t*a*b*(a*u+b*v)) := by
  linear_combination ((a+b)^2+3*c*(a+b)+9*c^2-3*a*b)*hc

theorem pell (h : Row e t u v d) :
    ((108*t^3-e^3)*(u+v)+36*t^2)^2 -
      3*e^3*(108*t^3-e^3)*(u-v)^2 = 12*e^3*t := by
  have hh : e^3*(u^2-u*v+v^2)=3*t*(3*t*(u+v)+1)^2 := by
    rw [h.norm, ← h.linear]
    ring
  linear_combination -4*(108*t^3-e^3)*hh

#print axioms transfer
#print axioms integral
#print axioms hesse
#print axioms pell
end ThreeCubesResearch.IDPellUnit
