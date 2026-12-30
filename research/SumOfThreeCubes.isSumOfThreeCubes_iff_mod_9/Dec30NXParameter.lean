import Dec30NXAmple

/-! A polynomial lift modulo the square of a sixth-degree denominator. -/

namespace ThreeCubesResearch.NX
open MarkedShift Dec27GE GUCone.Approx

set_option maxHeartbeats 2000000

namespace SplitShift

structure Parameter (n g C₀ D P B u t : ℤ) : Prop where
  den : C₀*B=n^2*P^6+g^9
  aux : C₀*u=n^3*g^12*P^5+D
  lift : g^12*t=u*B^2+n*P^2*(C₀*B+2*g^9)

variable {n g C₀ D P B u t p b K : ℤ}

theorem Parameter.small (h : Parameter n g C₀ D P B u t) :
    C₀*g^12*(B^3*n-P*t)=(n*g^21-D*P)*B^2-n*C₀*P^3*(C₀*B+2*g^9) := by
  linear_combination n*g^12*B^2*h.den - P*B^2*h.aux - C₀*P*h.lift

private theorem lift_quotient {r A K' c : ℤ} (h : r ≡ A*c [ZMOD A*K']) :
    ∃ v : ℤ, A*v=r ∧ v ≡ c [ZMOD K'] := by
  obtain ⟨i,hi⟩ := h.dvd
  exact ⟨c-K'*i,by linear_combination hi,Int.modEq_iff_dvd.mpr ⟨i,by ring⟩⟩

def base (n g p : ℤ) := n^2*p^6+g^9
def bias (n g C₀ p b : ℤ) :=
  C₀*(g^12*b-n*p^2*(C₀+2*g^9))-n^3*g^12*p^5

theorem parameter (hC : C₀=base n g p) (hD : D=bias n g C₀ p b)
    (hp : P ≡ p [ZMOD C₀*(g^12*K)]) :
    ∃ B u t : ℤ, Parameter n g C₀ D P B u t ∧
      B ≡ 1 [ZMOD K] ∧ t ≡ b [ZMOD K] := by
  have hb : n^2*P^6+g^9 ≡ C₀*1 [ZMOD C₀*(g^12*K)] := by
    rw [mul_one]
    have hx := ((hp.pow 6).mul_left (n^2)).add_right (g^9)
    rw [show n^2*p^6+g^9=C₀ from hC.symm] at hx
    exact hx
  have hu : n^3*g^12*P^5+D ≡ C₀*(g^12*b-n*p^2*(C₀+2*g^9)) [ZMOD C₀*(g^12*K)] := by
    convert ((hp.pow 5).mul_left (n^3*g^12)).add_right D using 1
    rw [hD]
    unfold bias
    ring
  obtain ⟨B,eb,sb⟩ := lift_quotient hb
  obtain ⟨u,eu,su⟩ := lift_quotient hu
  have et : u*B^2+n*P^2*(C₀*B+2*g^9) ≡ g^12*b [ZMOD g^12*K] := by
    have sp := hp.of_dvd (dvd_mul_left (g^12*K) C₀)
    convert (su.mul (sb.pow 2)).add (((sp.pow 2).mul_left n).mul
      ((sb.mul_left C₀).add_right (2*g^9))) using 1
    ring
  obtain ⟨t,lt,st⟩ := lift_quotient et
  exact ⟨B,u,t,⟨eb,eu,lt⟩,sb.of_dvd (dvd_mul_left _ _),st⟩

#print axioms Parameter.small
#print axioms parameter

end SplitShift

end ThreeCubesResearch.NX
