import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The inverse-tangent discriminant at any affine rational point of a
noncube target is a geometrically smooth plane quartic. -/

namespace ThreeCubesResearch.SplitLatticeQuartic

variable {K : Type*} [Field K] [CharZero K]

def F (v : Fin 3 → K) := v 0^3+v 1^3+v 2^3
def B (v u : Fin 3 → K) := v 0^2*u 0+v 1^2*u 1+v 2^2*u 2

def quartic (P V : Fin 3 → K) := 3*(B V P)^2-4*F V*B P V

def slope (P V : Fin 3 → K) (i : Fin 3) :=
  3*B P V*(V i)^2-3*B V P*V i*P i+F V*(P i)^2

omit [CharZero K] in
/-- The coefficient of the first-order coordinate increment is −4 times
the indicated slope. This identifies all three Jacobian entries. -/
theorem increment (P V : Fin 3 → K) (i : Fin 3) (t : K) :
    quartic P (Function.update V i (V i+t))=quartic P V-4*slope P V i*t+
      (6*B V P*P i-12*B P V*V i)*t^2-4*B P V*t^3-(P i)^2*t^4 := by
  have d01 : (0:Fin 3)≠1 := by decide
  have d02 : (0:Fin 3)≠2 := by decide
  have d12 : (1:Fin 3)≠2 := by decide
  fin_cases i <;> simp [quartic,slope,B,F,Function.update,d01,d02,d12,d01.symm,d02.symm,d12.symm] <;> ring

omit [CharZero K] in
private theorem boundary_pair {a b x y : K} (non : x≠0 ∨ y≠0) (c : x^3+y^3=0)
    (f : a^2*x+b^2*y=0) (g : x^2*a+y^2*b=0) : a^3+b^3=0 := by
  have xn : x≠0 := by
    intro h;rw [h] at c;simp at c;exact non.elim (fun z => z h) (fun z => z c)
  have yn : y≠0 := by
    intro h;rw [h] at c;simp at c;exact xn c
  apply (mul_eq_zero.mp (show x*y*(a^3+b^3)=0 by
    linear_combination (a*y+b*x)*f-a*b*g)).resolve_left (mul_ne_zero xn yn)

omit [CharZero K] in
private theorem no_line {P V : Fin 3 → K} (nz : V≠0) (n : F P≠0) (nc : ∀ i, F P≠P i^3)
    (c : F V=0) (a : B P V=0) (b : B V P=0) : False := by
  have van : V 0*V 1*V 2*F P=0 := by
    unfold B F at *
    linear_combination (P 0*V 1*V 2+P 1*V 0*V 2+P 2*V 0*V 1)*a-
      (P 0*P 1*V 2+P 0*P 2*V 1+P 1*P 2*V 0)*b+P 0*P 1*P 2*c
  have zero := (mul_eq_zero.mp van).resolve_right n
  rcases mul_eq_zero.mp zero with ab|v2
  · rcases mul_eq_zero.mp ab with v0|v1
    · have pair := boundary_pair (a:=P 1) (b:=P 2) (x:=V 1) (y:=V 2)
        (by by_contra! h;apply nz;funext i;fin_cases i <;> simp_all)
        (by simpa [F,v0] using c) (by simpa [B,v0] using a) (by simpa [B,v0] using b)
      exact nc 0 (by unfold F;linear_combination pair)
    · have pair := boundary_pair (a:=P 0) (b:=P 2) (x:=V 0) (y:=V 2)
        (by by_contra! h;apply nz;funext i;fin_cases i <;> simp_all)
        (by simpa [F,v1] using c) (by simpa [B,v1] using a) (by simpa [B,v1] using b)
      exact nc 1 (by unfold F;linear_combination pair)
  · have pair := boundary_pair (a:=P 0) (b:=P 1) (x:=V 0) (y:=V 1)
      (by by_contra! h;apply nz;funext i;fin_cases i <;> simp_all)
      (by simpa [F,v2] using c) (by simpa [B,v2] using a) (by simpa [B,v2] using b)
    exact nc 2 (by unfold F;linear_combination pair)

/-- The discriminant and all its partial derivatives cannot vanish at the
same projective direction. The field may be algebraically closed. -/
theorem nonsingular {P V : Fin 3 → K} (nz : V≠0) (n : F P≠0) (nc : ∀ i, F P≠P i^3)
    (disc : quartic P V=0) : ∃ i, slope P V i≠0 := by
  by_contra! grad
  by_cases ha : B P V=0
  · have hb : B V P=0 := by
      unfold quartic at disc
      rw [ha] at disc
      simpa [mul_eq_zero] using disc
    have cn : F V=0 := by
      by_contra bad
      have Pzero (i : Fin 3) : P i=0 := by
        have h := grad i
        simpa [slope,ha,hb,bad] using h
      exact n (by simp [F,Pzero])
    exact no_line nz n nc cn ha hb
  · have rd (i : Fin 3) : 2*B P V*V i=B V P*P i := by
      have h : (2*B P V*V i-B V P*P i)^2=0 := by
        unfold quartic at disc
        have e := grad i
        unfold slope at e
        linear_combination (4*B P V*e+(P i)^2*disc)/3
      simpa [sub_eq_zero] using h
    let t := B V P/(2*B P V)
    have v (i : Fin 3) : V i=t*P i := by
      dsimp [t]
      field_simp [ha];linear_combination rd i
    have tn : t≠0 := by
      intro h;apply nz;funext i;simp [v i,h]
    have eq : quartic P V= -t^4*(F P)^2 := by unfold quartic F B;simp_rw [v];ring
    exact (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ tn)) (pow_ne_zero _ n)) (eq.symm.trans disc)

/-- Smoothness persists over every characteristic-zero field extension of
the rationals when the affine target is a rational noncube. -/
theorem rational_target {n : ℚ} {P : Fin 3 → ℚ} (noncube : ∀ q : ℚ, q^3≠n) (point : F P=n)
    (V : Fin 3 → K) (nz : V≠0) (disc : quartic (fun i => (P i:K)) V=0) :
    ∃ i, slope (fun j => (P j:K)) V i≠0 := by
  have eq : F (fun i => (P i:K))=(n:K) := by dsimp [F] at point ⊢;exact_mod_cast point
  have nn : n≠0 := by intro h;exact noncube 0 (by rw [h];ring)
  apply nonsingular nz _ _ disc
  · rw [eq];exact_mod_cast nn
  · intro i;rw [eq];exact_mod_cast (Ne.symm (noncube (P i)))

end ThreeCubesResearch.SplitLatticeQuartic
