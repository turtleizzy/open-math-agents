import CubicGapExceptionalGenericBase
import CubicGapExceptionalMovingInfinite

/-! Genuine rational points on arbitrarily many primitive-shift Pell
conics, on a single locally integral tangent chart for each admissible target. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalEveryTargetMoving
open CubicGapExceptionalEveryTargetCenter CubicGapExceptionalStandardForms CubicGapExceptionalTangentChart
open CubicGapExceptionalContraction CubicGapExceptionalLocalGeometry CubicGapExceptionalLocalWindows
open CubicGapExceptionalMovingPlaces CubicGapExceptionalGermPatch CubicGapExceptionalAuxiliaryLift
open CubicGapExceptionalParametrization CubicGapExceptionalPolarGerm CubicGapCrossedGeometry
local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

abbrev A {n : ℤ} (W : Ordinary n) := a n W.x W.z
abbrev B {n : ℤ} (W : Ordinary n) := b n W.x W.y W.z
abbrev D {n : ℤ} (W : Ordinary n) := d n W.x W.y W.z
abbrev K {n : ℤ} (W : Ordinary n) := twist W.x W.y W.z

structure Seed {n : ℤ} (W : Ordinary n) (S : Finset Nat.Primes) where
  x : ℚ
  y : ℚ
  s : ℚ
  t : ℚ
  xn : x≠0
  tn : t≠0
  null : CubicGapExceptionalContraction.polar (A W:ℚ) (B W) 0 (D W) s t x y=0
  reg : scalar (A W:ℚ) (B W) 0 (D W) (K W) x y s t 0≠0
  square : IsSquare (disc (A W:ℚ) (B W) 0 (D W) s t)
  positive : 0<disc (A W:ℝ) (B W) 0 (D W) (s:ℝ) (t:ℝ)
  integral : ∀ p : S, Integral (CubicGapCrossedGeometry.chart (F n W.x W.y W.z W.e) (x:ℚ_[p.1.1]) (y:ℚ_[p.1.1]))

theorem squares {R : Type*} [Field R] (a b d x y : R) :
    disc a b 0 d (-dy b 0 d x y) (dx a b 0 x y)=hessian a b 0 d x y^2 := by
  rw [←(CubicGapExceptionalPolarDirections.rotated a b 0 d x y).2]
  dsimp [disc,hessian]; ring

theorem seed {n : ℤ} (hn : n≠0) (W : Ordinary n) (S : Finset Nat.Primes)
    (P Q : Polynomial ℝ) (pn : P≠0) (qn : Q≠0) :
    ∃ Z : Seed W S, P.eval ((Z.s:ℝ)/Z.t)≠0 ∧ Q.eval ((Z.y:ℝ)/Z.x)≠0 := by
  obtain ⟨U,g,intg⟩ := CubicGapExceptionalGenericBase.choose hn W S P Q pn qn
  let x := U 0
  let y := U 1
  let t := dx (A W:ℚ) (B W) 0 x y
  let s := -dy (B W:ℚ) 0 (D W) x y
  have cs : (s:ℝ)= -dy (B W:ℝ) 0 (D W) (x:ℝ) y := by dsimp [s,dy]; push_cast; rfl
  have ct : (t:ℝ)= dx (A W:ℝ) (B W) 0 (x:ℝ) y := by dsimp [t,dx]; push_cast; rfl
  obtain ⟨ux,tt,f,g,h,l⟩ := g
  have kn : K W≠0 := by
    dsimp only [K]; rw [discriminant,W.on_surface]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr W.nz.1) W.nz.2.1) (pow_ne_zero _ W.nz.2.2.1))
      (mul_ne_zero hn (pow_ne_zero _ W.nz.2.2.2))
  have aux : CubicGapExceptionalNullEliminant.aux (A W:ℚ) (B W) 0 (D W) (K W) x y≠0 := by
    dsimp [CubicGapExceptionalNullEliminant.aux,CubicGapExceptionalContraction.polar] at l ⊢
    exact_mod_cast l
  change (x:ℝ)≠0 at ux
  refine ⟨⟨x,y,s,t,by exact_mod_cast ux,?_,(CubicGapExceptionalPolarDirections.rotated ..).1,
    ?_,⟨hessian (A W:ℚ) (B W) 0 (D W) x y,by rw [squares,pow_two]⟩,?_,intg⟩,?_,g⟩
  · have tnr : (t:ℝ)≠0 := ct.symm ▸ tt
    exact_mod_cast tnr
  · rw [scalar_zero]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (by exact_mod_cast kn))) aux
  · rw [cs,ct,squares]; exact sq_pos_of_ne_zero h
  · change P.eval ((s:ℝ)/(t:ℝ))≠0
    rw [cs,ct]; exact f

theorem moves {n : ℤ} (hn : n≠0) (W : Ordinary n) (S : Finset Nat.Primes) (Z : Seed W S)
    (R : Set (ℝ×ℝ×ℝ)) (E : (p : S)→Set (ℚ_[p.1.1]×ℚ_[p.1.1]×ℚ_[p.1.1]))
    (op : IsOpen R) (mem : coords Z.x Z.y Z.s Z.t∈R) (fo : ∀ p, IsOpen (E p)) (fm : ∀ p, coords Z.x Z.y Z.s Z.t∈E p)
    (avoid : Finset ℚ) :
    ∃ T : Fin 4→ℚ, move (A W:ℚ) (B W) 0 (D W) (K W) T=0 ∧
      ¬IsSquare (disc (A W:ℚ) (B W) 0 (D W) (T 2) (T 3)) ∧ T 2/T 3∉avoid ∧
      (fun i => (T i:ℝ))∈allowed R ∧ ∀ p : S, (fun i => (T i:ℚ_[p.1.1]))∈allowed (E p) := by
  obtain ⟨az,irr⟩ := CubicGapExceptionalTangentIrreducible.irreducible (n:=n) (e:=W.e) W.nz.1 W.nz.2.2.1 W.distinct.1 W.distinct.2.1 W.distinct.2.2
  rw [CubicGapExceptionalSplitLevel.coefficient_zero] at irr
  have kn : K W≠0 := by
    dsimp only [K]; rw [discriminant,W.on_surface]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr W.nz.1) W.nz.2.1) (pow_ne_zero _ W.nz.2.2.1))
      (mul_ne_zero hn (pow_ne_zero _ W.nz.2.2.2))
  exact CubicGapExceptionalMovingInfinite.avoid (A W) (B W) 0 (D W) (K W) az kn irr Z.x Z.y Z.s Z.t Z.xn Z.tn Z.null Z.reg Z.square
    S R E op mem fo fm avoid

#print axioms seed
#print axioms moves
end ThreeCubesResearch.CubicGapExceptionalEveryTargetMoving
