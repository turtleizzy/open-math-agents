import UniformExceptionalPairs
import UniformFirstPath
import SecantCenters

/-! Transporting the finite exceptional pairs of the normalized unit
surface to a pair of integral paths at the actual target. -/
open Polynomial
namespace ThreeCubesResearch.UniformGeometry
open CubicPath SecantCenters UniformFirstPath UniformProjection UniformFiberBezout

private def raw {R : Type*} [CommRing R] (p q : Point R) (i : Fin 4) : R :=
  UniformFiberBezout.mix q p*p i-UniformFiberBezout.mix p q*q i

private theorem twist_chord {R : Type*} [CommRing R] (c : R) (p q : Point R) :
    twist c (CubicPath.chord (c^3) p q)=raw (twist c p) (twist c q) := by
  have m (p q : Point R) : UniformFiberBezout.mix (twist c p) (twist c q)=CubicPath.mix (c^3) p q := by
    simp [twist,UniformFiberBezout.mix,CubicPath.mix]; ring
  funext i
  simp only [raw,m]
  fin_cases i <;> simp [twist,CubicPath.chord] <;> ring

private theorem raw_scale {R : Type*} [CommRing R] (s : R) (p q : Point R) :
    raw p (scale s q)=scale (s^2) (raw p q) := by
  funext i; simp [raw,scale,UniformFiberBezout.mix]; ring

theorem finite {n : ℤ} {A B : Point ℤ[X]} (j : Fin 14) {r s u v : ℂ}
    (hr : r^3=(n:ℂ)) (hs : s≠0) (hu : u≠0) (hv : v≠0)
    (hA : ∀ x : ℂ, twist r (atComplex A x)=first j (u*x))
    (hB : ∀ y : ℂ, twist r (atComplex B y)=scale s (rho (omitZero j) (rvec (v*y))))
    (hbase : ∀ x : ℂ, ∃ i,first j x i≠0) : (exceptional n A B).Finite := by
  let f : ℂ × ℂ → ℂ × ℂ := fun w => (u*w.1,v*w.2)
  have inj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ eq
    exact Prod.ext (mul_left_cancel₀ hu (congrArg Prod.fst eq))
      (mul_left_cancel₀ hv (congrArg Prod.snd eq))
  apply ((finite_exceptional j hbase).preimage inj.injOn).subset
  rintro ⟨x,y⟩ ⟨d,i,z⟩
  let Q := CubicPath.chord (n:ℂ) (atComplex A x) (atComplex B y)
  have eq : twist r Q = scale (s^2) (UniformFiberBezout.chord (first j (u*x)) (omitZero j) (v*y)) := by
    change twist r (CubicPath.chord (n:ℂ) _ _)=_
    rw [←hr,twist_chord,hA,hB,raw_scale]
    rfl
  have ez : twist r Q i.castSucc=0 := by fin_cases i <;> exact z
  have ed : twist r Q 3=0 := by change r*Q 3=0; rw [show Q 3=0 from d,mul_zero]
  exact ⟨i,(mul_eq_zero.mp ((congrFun eq 3).symm.trans ed)).resolve_left (pow_ne_zero _ hs),
    (mul_eq_zero.mp ((congrFun eq i.castSucc).symm.trans ez)).resolve_left (pow_ne_zero _ hs)⟩

#print axioms finite
end ThreeCubesResearch.UniformGeometry
