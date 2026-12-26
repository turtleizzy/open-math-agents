import Dec26LineSextic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith

/-! Norm identity for a family of conics. We keep the rotation arbitrary.
The cubic surface only requires the sum of the pair and its norm. -/
namespace ThreeCubesResearch.CubicLine

theorem factor {R : Type*} [CommRing R] (n z d T : R) :
    (3*d^2*z-d^3-2*n)^2+3*(T*(d-z))^2-4*(n-d^3)*(n-z^3)=
      (d-z)^2*(3*T^2+4*(n-d^3)*z+d^4+8*n*d) := by ring

structure Chart (n x y z r u : ℤ) (d T p : ℚ) : Prop where
  nz : p ≠ 0
  norm : r^2+3*u^2=4*(x^2-x*y+y^2)
  conic : 3*T^2+4*(n-d^3)*z+d^4+8*n*d=0
  pair : p^2=((x:ℚ)+y)*(n-d^3)
  trace : p*r=3*d^2*z-d^3-2*n
  diff : p*u=T*(d-z)

variable {n x y z r u : ℤ} {d T p : ℚ}

theorem Chart.sound (h : Chart n x y z r u d T p) :
    x^3+y^3+z^3=n := by
  have hn : (r:ℚ)^2+3*u^2=4*((x:ℚ)^2-x*y+y^2) := by exact_mod_cast h.norm
  have e := factor (n:ℚ) z d T
  rw [←h.trace,←h.diff,h.conic,mul_zero] at e
  have hP : (n:ℚ)-d^3 ≠ 0 := (mul_ne_zero_iff.mp (h.pair ▸ pow_ne_zero 2 h.nz)).2
  suffices w : (x:ℚ)^3+y^3+z^3=n by exact_mod_cast w
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (4:ℚ)≠0) hP)
  linear_combination e-p^2*hn-4*((x:ℚ)^2-x*y+y^2)*h.pair

theorem Chart.sextic (h : Chart n x y z r u d T p) :
    (3*d^2*z-d^3-2*n)^2=(((x+y)*r^2:ℤ):ℚ)*(n-d^3) := by
  push_cast
  rw [←h.trace,mul_pow,h.pair]
  ring

/-- Denominators cannot occur in any of the three parameters. -/
theorem Chart.integral (h : Chart n x y z r u d T p) :
    ∃ D W P : ℤ, (D:ℚ)=d ∧ (W:ℚ)=T ∧ (P:ℚ)=p := by
  obtain ⟨D,rfl⟩ := integral_parameter h.sextic
  have hp : IsIntegral ℤ (p^2) := by
    rw [h.pair,show ((x:ℚ)+y)*(n-(D:ℚ)^3)=(((x+y)*(n-D^3):ℤ):ℚ) by push_cast; rfl]
    exact isIntegral_algebraMap
  obtain ⟨P,hP⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (K:=ℚ) (R:=ℤ) (by decide : 0<2) hp
  have hT : T^2=Rat.divInt (-4*(n-D^3)*z-D^4-8*n*D) 3 := by
    rw [Rat.divInt_eq_div]
    push_cast
    linear_combination h.conic/3
  have hd := Rat.den_dvd (-4*(n-D^3)*z-D^4-8*n*D) 3
  rw [←hT,Rat.den_pow] at hd
  have hd' : T.den^2 ∣ 3 := by exact_mod_cast hd
  have hle := Nat.le_of_dvd (by decide : 0 < 3) hd'
  have hone : T.den = 1 := by
    have ha := T.den_pos
    by_contra hne
    have h2 : 2 ≤ T.den := by omega
    nlinarith
  exact ⟨D,T.num,P,rfl,(Rat.den_eq_one_iff T).mp hone,hP⟩

theorem Chart.no_odd (h : Chart n x y z (x+y) u d T p) : 2 ∣ n := by
  apply even_target (s:=x+y) (z:=z) (d:=d) (t:=T) h.conic
  rw [h.sextic]
  push_cast
  ring

#print axioms factor
#print axioms Chart.sound
#print axioms Chart.integral
#print axioms Chart.no_odd
end ThreeCubesResearch.CubicLine
