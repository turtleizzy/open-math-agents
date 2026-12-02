import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

/-! A rational curve invariant under a transposition can have fixed points
on the diagonal plane section. The section 2x³+z³=114d³ is anisotropic
over the rationals. -/
namespace ThreeCubesResearch.SymmetricPellObstruction

private theorem local19 : ∀ x z : ZMod 19, 2*x^3+z^3=0 → x=0 ∧ z=0 := by decide +kernel

theorem anisotropic_int (x z d : ℤ) (sol : 2*x^3+z^3=114*d^3) : x=0 ∧ z=0 ∧ d=0 := by
  generalize eq : x.natAbs+z.natAbs+d.natAbs=N
  induction N using Nat.strong_induction_on generalizing x z d with
  | h N ih =>
    letI : Fact (Nat.Prime 19) := ⟨by decide⟩
    let φ := Int.castRingHom (ZMod 19)
    have modEq := congrArg φ sol
    have c114 : (114:ZMod 19)=0 := by decide
    obtain ⟨zx,zz⟩ := local19 (x:ZMod 19) (z:ZMod 19) (by simpa [φ,c114] using modEq)
    obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 zx
    obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 zz
    have new : 19*(19*(2*a^3+b^3))=6*d^3 := by rw [ha,hb] at sol; norm_num at sol; ring_nf at sol ⊢; linarith only [sol]
    have mod2 := congrArg φ new
    have c19 : (19:ZMod 19)=0 := by decide
    have c6 : (6:ZMod 19)≠0 := by decide
    have zd : (d:ZMod 19)=0 := by
      by_contra nd
      exact (mul_ne_zero c6 (pow_ne_zero 3 nd)) (by simpa [φ,c19] using mod2.symm)
    obtain ⟨c,hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 zd
    have ns : 2*a^3+b^3=114*c^3 := by rw [ha,hb,hd] at sol; norm_num at sol; ring_nf at sol ⊢; linarith only [sol]
    rw [ha,hb,hd] at eq ⊢
    simp only [Int.natAbs_mul] at eq
    norm_num at eq
    by_cases sz : a.natAbs+b.natAbs+c.natAbs=0
    · have a0 : a.natAbs=0 := by omega
      have b0 : b.natAbs=0 := by omega
      have c0 : c.natAbs=0 := by omega
      simp [Int.natAbs_eq_zero.1 a0,Int.natAbs_eq_zero.1 b0,Int.natAbs_eq_zero.1 c0]
    obtain ⟨az,bz,cz⟩ := ih _ (show a.natAbs+b.natAbs+c.natAbs<N by omega) a b c ns rfl
    simp [az,bz,cz]

theorem anisotropic (x z d : ℚ) (sol : 2*x^3+z^3=114*d^3) : x=0 ∧ z=0 ∧ d=0 := by
  let m : ℤ := (x.den:ℤ)*z.den*d.den
  let a : ℤ := x.num*z.den*d.den
  let b : ℤ := (x.den:ℤ)*z.num*d.den
  let c : ℤ := (x.den:ℤ)*z.den*d.num
  have uv (v : ℚ) : (v.den:ℚ)*v=v.num := by
    have h := (div_eq_iff (by exact_mod_cast v.den_ne_zero : (v.den:ℚ)≠0)).1 (Rat.num_div_den v)
    simpa [mul_comm] using h.symm
  have eqA : (m:ℚ)*x=a := by dsimp [m,a]; push_cast; linear_combination (z.den:ℚ)*(d.den:ℚ)*uv x
  have eqB : (m:ℚ)*z=b := by dsimp [m,b]; push_cast; linear_combination (x.den:ℚ)*(d.den:ℚ)*uv z
  have eqC : (m:ℚ)*d=c := by dsimp [m,c]; push_cast; linear_combination (x.den:ℚ)*(z.den:ℚ)*uv d
  have pos : (m:ℚ)≠0 := by dsimp [m]; positivity
  have intsol : 2*a^3+b^3=114*c^3 := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [←eqA,←eqB,←eqC]
    linear_combination (m:ℚ)^3*sol
  obtain ⟨az,bz,cz⟩ := anisotropic_int a b c intsol
  exact ⟨(mul_eq_zero.1 (eqA.trans (by simp [az]))).resolve_left pos,
    (mul_eq_zero.1 (eqB.trans (by simp [bz]))).resolve_left pos,
    (mul_eq_zero.1 (eqC.trans (by simp [cz]))).resolve_left pos⟩

def F (P : Fin 3 → ℚ) : ℚ := 2*P 0^3+P 1^3-114*P 2^3

def polar (P Q : Fin 3 → ℚ) : ℚ := 2*P 0^2*Q 0+P 1^2*Q 1-114*P 2^2*Q 2

private theorem vanish {P : Fin 3 → ℚ} (z : F P=0) : P=0 := by
  obtain ⟨a,b,c⟩ := anisotropic _ _ _ (sub_eq_zero.1 z)
  funext i
  fin_cases i <;> assumption

/-- These two coefficient equations express F(A+sqrt(Δ)B)=0.
Anisotropy persists over every quadratic field. -/
theorem quadratic_coordinates (A B : Fin 3 → ℚ) (Δ : ℚ) (hd : Δ≠0)
    (s : F A+3*Δ*polar B A=0) (t : 3*polar A B+Δ*F B=0) : A=0 ∧ B=0 := by
  by_cases b : F B=0
  · have bz := vanish b
    subst B
    exact ⟨vanish (by simpa [polar] using s),rfl⟩
  let u := -3*polar B A/F B
  have ur : u*F B= -3*polar B A := by dsimp [u]; field_simp
  have fac : F (fun i => A i+u*B i)=0 := by
    have e : F (fun i => A i+u*B i)=F A+3*u*polar A B+3*u^2*polar B A+u^3*F B := by
      simp [F,polar]; ring
    rw [e]
    linear_combination s + u*t + (u^2-Δ)*ur
  have all := vanish fac
  have aa : A=fun i => -u*B i := by
    funext i
    have hh := congrFun all i
    change A i+u*B i=0 at hh
    linarith
  have p1 : polar A B=u^2*F B := by rw [aa]; simp [polar,F]; ring
  have p2 : polar B A= -u*F B := by rw [aa]; simp [polar,F]; ring
  rw [p2] at ur
  have uz : u=0 := by
    apply (mul_eq_zero.1 (show u*F B=0 by linarith)).resolve_right b
  rw [p1,uz] at t
  simp [hd,b] at t

/-- Every point of the diagonal cubic over a nondegenerate quadratic
algebra is the zero vector. This rules out a fixed point of a reflection
on the affine diagonal section even when its parameter is quadratic. -/
theorem quadratic_anisotropic (Δ : ℚ) (hd : Δ≠0) (x z d : QuadraticAlgebra ℚ Δ 0)
    (sol : 2*x^3+z^3=114*d^3) : x=0 ∧ z=0 ∧ d=0 := by
  let A : Fin 3 → ℚ := ![x.re,z.re,d.re]
  let B : Fin 3 → ℚ := ![x.im,z.im,d.im]
  have eqr := congrArg QuadraticAlgebra.re sol
  have eqi := congrArg QuadraticAlgebra.im sol
  simp [pow_succ,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] at eqr eqi
  obtain ⟨ar,bi⟩ := quadratic_coordinates A B Δ hd (by dsimp [F,polar,A,B]; linear_combination eqr)
    (by dsimp [F,polar,A,B]; linear_combination eqi)
  have point (j : Fin 3) : A j=0 ∧ B j=0 := ⟨congrFun ar j,congrFun bi j⟩
  exact ⟨QuadraticAlgebra.ext (point 0).1 (point 0).2,
    QuadraticAlgebra.ext (point 1).1 (point 1).2,QuadraticAlgebra.ext (point 2).1 (point 2).2⟩

#print axioms quadratic_anisotropic
#print axioms quadratic_coordinates
#print axioms anisotropic
end ThreeCubesResearch.SymmetricPellObstruction
