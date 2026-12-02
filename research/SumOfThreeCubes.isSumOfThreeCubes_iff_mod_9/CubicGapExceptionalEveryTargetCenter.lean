import CubicGapExceptionalIntegralPlaces
import CubicGapExceptionalTangentIrreducible

/-! On every admissible nonzero target, one fixed integral nodal tangent
chart has locally integral rational points at every rational prime. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalEveryTargetCenter
open CubicPath TangentPencil CubicGapExceptionalTangentChart CubicGapExceptionalTangentIrreducible
open CubicGapExceptionalIntegralPlaces CubicGapExceptionalTangentProjection UniformPrimeProgressions

structure Ordinary (n : ℤ) where
  x : ℤ
  y : ℤ
  z : ℤ
  e : ℤ
  on_surface : x^3+y^3+z^3=n*e^3
  nz : x≠0 ∧ y≠0 ∧ z≠0 ∧ e≠0
  distinct : x^2≠y^2 ∧ x^2≠z^2 ∧ y^2≠z^2
  locallyIntegral : ∀ p : ℕ, p.Prime → ∃ (s t h : ℚ) (R : Point ℤ), h≠0 ∧ ¬(p:ℤ)∣R 3 ∧
    chart (n:ℚ) x y z e s t=scale h (fun i => (R i:ℚ))

theorem every {n : ℤ} (hn : n≠0) (adm : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) : Nonempty (Ordinary n) := by
  have he : IsCoprime (6*(1:ℕ):ℤ) 1 := isCoprime_one_right
  obtain ⟨P,g,op,dsize,p6,xn,xy,xz,yz,prim,cop,hg,loc⟩ :=
    centers_of_base UniformProjection.first_base_free n hn adm 1 one_ne_zero 1 he
  have dz : P 3≠0 := by intro z; rw [z] at dsize; norm_num at dsize
  have non (i : Fin 3) : P i.castSucc≠0 := by
    intro z
    have co := cop i
    rw [z,Int.isCoprime_iff_gcd_eq_one] at co
    simp at co
    omega
  have all := every_prime n P g op (by simpa using p6) prim cop hg (by simpa using loc)
  refine ⟨⟨P 0,P 1,P 2,P 3,op,⟨xn,non 1,non 2,dz⟩,⟨xy,xz,yz⟩,?_⟩⟩
  intro p pp
  obtain ⟨W,R,g₀,gn,wt,eqn,vp⟩ := all p pp
  let P₀ := O (P 0:ℚ) (P 1:ℚ) (P 2:ℚ) (P 3:ℚ)
  let W₀ : Point ℚ := fun i => W i
  have eqP (i : Fin 4) : P₀ i=(P i:ℚ) := by fin_cases i <;> rfl
  have on : (P 0:ℚ)^3+(P 1:ℚ)^3+(P 2:ℚ)^3=(n:ℚ)*(P 3:ℚ)^3 := by exact_mod_cast op
  have zn : P 2≠0 := non 2
  have zr : (P 2:ℚ)≠0 := by exact_mod_cast zn
  have qz := (nonsingular xn zn xz).1
  have qr : q₁ (P 0:ℚ) (P 2:ℚ)≠0 := by dsimp [q₁] at qz ⊢; exact_mod_cast qz
  have tan : mix (n:ℚ) P₀ W₀=0 := by
    dsimp [mix] at wt ⊢; simp only [eqP,W₀]; exact_mod_cast wt
  obtain ⟨s,t,hit⟩ := all_directions (n:ℚ) (P 0) (P 1) (P 2) (P 3) W₀ on zr qr tan
  refine ⟨s,t,(P 3:ℚ)^3*g₀,R,mul_ne_zero (pow_ne_zero _ (by exact_mod_cast dz)) (by exact_mod_cast gn),vp,?_⟩
  rw [hit]; funext i
  have hh := congrFun eqn i
  have hr : third (n:ℚ) P₀ W₀ i=(g₀:ℚ)*(R i:ℚ) := by
    dsimp [third,surface,mix,scale] at hh ⊢; simp only [eqP,W₀]; exact_mod_cast hh
  change (P 3:ℚ)^3*third (n:ℚ) P₀ W₀ i=_
  rw [hr]; dsimp [scale]; ring

#print axioms every
end ThreeCubesResearch.CubicGapExceptionalEveryTargetCenter
