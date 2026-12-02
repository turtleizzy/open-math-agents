import CubicNormPlane
import BinaryCubicValues
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.ComputeDegree

namespace ThreeCubesResearch.BinaryCubicValues
open Polynomial

private theorem norm_sub_gen {K E : Type*} [Field K] [Field E] [Algebra K E]
    (pb : PowerBasis K E) (t : K) :
    Algebra.norm K (algebraMap K E t-pb.gen)=(minpoly K pb.gen).eval t := by
  classical
  rw [← charpoly_leftMulMatrix pb, Matrix.eval_charpoly, Algebra.norm_eq_matrix_det pb.basis,
    map_sub,AlgHom.commutes]
  rfl

private noncomputable def pencil {K E : Type*} [Field K] [Field E] [Algebra K E]
    (θ : E) : K×K →ₗ[K] E where
  toFun z := algebraMap K E z.1 - algebraMap K E z.2*θ
  map_add' x y := by simp; ring
  map_smul' c v := by simp [Algebra.smul_def]; ring

private theorem pencil_inj {K E : Type*} [Field K] [Field E] [Algebra K E]
    (θ : E) (hθ : ∀ t, θ≠algebraMap K E t) : Function.Injective (pencil (K:=K) θ) := by
  apply (LinearMap.ker_eq_bot.mp ?_)
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨x,y⟩ hz
  change algebraMap K E x - algebraMap K E y*θ=0 at hz
  have eq := sub_eq_zero.mp hz
  by_cases hy : y=0
  · subst y
    simp at eq
    simp [eq]
  · exfalso
    apply hθ (x/y)
    rw [map_div₀,eq,mul_comm, mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).2 hy)]

private theorem irreducible_form {K : Type*} [Field K] [Fintype K]
    {a b c d r : K} (ha : a≠0) (hr : r≠0) (h : ∀ t, form a b c d t 1≠0)
    (h3 : 3∣Fintype.card K-1) : ∃ x y, form a b c d x y=r := by
  classical
  let f : K[X] := X^3+C (b/a)*X^2+C (c/a)*X+C (d/a)
  have mon : f.Monic := by dsimp [f]; monicity <;> norm_num
  have deg : f.natDegree=3 := by dsimp [f]; compute_degree <;> norm_num
  have noRoot : ∀ x, ¬IsRoot f x := by
    intro x he
    apply h x
    change f.eval x=0 at he
    simp [f] at he
    dsimp [form]
    field_simp at he
    linear_combination he
  have irr := Polynomial.irreducible_of_degree_le_three_of_not_isRoot (p:=f)
    (by rw [deg]; decide) noRoot
  let : Fact (Irreducible f) := ⟨irr⟩
  let E := AdjoinRoot f
  let pb := AdjoinRoot.powerBasis mon.ne_zero
  let : FiniteDimensional K E := Module.Finite.of_basis pb.basis
  let : Fintype E := Fintype.ofEquiv (Fin pb.dim → K) pb.basis.equivFun.toEquiv.symm
  have minp : minpoly K pb.gen=f := AdjoinRoot.minpoly_powerBasis_gen_of_monic mon
  have hE : Module.finrank K E=3 := by rw [pb.finrank]; exact deg
  have hθ : ∀ t, pb.gen≠algebraMap K E t := by
    intro t he
    rw [he,minpoly.eq_X_sub_C] at minp
    have dd := congrArg Polynomial.natDegree minp
    simp [deg] at dd
  let α := pencil (K:=K) pb.gen
  have hp : Module.finrank K (LinearMap.range α)=2 := by
    rw [LinearMap.finrank_range_of_inj (pencil_inj _ hθ),Module.finrank_prod]
    simp
  obtain ⟨z,⟨⟨x,y⟩,he⟩,hn⟩ := Singer.norm_on_plane _ hp hE h3 (r/a) (div_ne_zero hr ha)
  subst z
  change Algebra.norm K (algebraMap K E x-algebraMap K E y*pb.gen)=r/a at hn
  refine ⟨x,y,?_⟩
  by_cases hy : y=0
  · subst y
    simp [Algebra.norm_algebraMap,hE] at hn
    simp [form]
    rw [hn]
    field_simp
  · have factor : algebraMap K E x-algebraMap K E y*pb.gen =
        algebraMap K E y*(algebraMap K E (x/y)-pb.gen) := by
      rw [mul_sub,←map_mul,mul_comm y,div_mul_cancel₀ _ hy]
    rw [factor,map_mul,Algebra.norm_algebraMap,hE,norm_sub_gen,minp] at hn
    simp [f] at hn
    field_simp at hn
    unfold form
    linear_combination hn

private theorem of_no_projective_root {p : ℕ} [Fact p.Prime]
    {a b c d r : ZMod p} (ha : a≠0) (hf : ∀ t, form a b c d t 1 ≠ 0) (hr : r≠0) :
    ∃ x y : ZMod p, form a b c d x y=r := by
  by_cases h3 : 3∣p-1
  · exact irreducible_form ha hr hf (by rwa [ZMod.card])
  have cop : (Nat.card (ZMod p)ˣ).Coprime 3 := by
    rw [Nat.card_units,Nat.card_eq_fintype_card,ZMod.card]
    exact Nat.coprime_comm.mp ((by decide : Nat.Prime 3).coprime_iff_not_dvd.2 h3)
  obtain ⟨x,hx⟩ := cop.pow_left_bijective.2 (Units.mk0 (r/a) (div_ne_zero hr ha))
  have he : (x:ZMod p)^3=r/a := congrArg Units.val hx
  use x,0
  simp [form,he]
  field_simp

/-- A nonsingular binary cubic over a prime field of order at least eleven
represents every nonzero field element. -/
theorem nonsingular_surjective {p : ℕ} [Fact p.Prime] (hp : 11≤p)
    {a b c d r : ZMod p} (hd : discriminant a b c d≠0) (hr : r≠0) :
    ∃ x y : ZMod p, form a b c d x y=r := by
  classical
  by_cases H : a=0 ∨ ∃ t, form a b c d t 1=0
  · exact of_projective_root hp hd hr H
  push Not at H
  obtain ⟨ha,hf⟩ := H
  exact of_no_projective_root ha hf hr

private theorem linear_factor_all {p : ℕ} [Fact p.Prime] (hp : 11≤p)
    {a b c r : ZMod p} (hab : a≠0 ∨ b≠0) (hr : r≠0) :
    ∃ x y, y*(a*x^2+b*x*y+c*y^2)=r := by
  by_cases ha : a=0
  · subst a
    have hb := hab.resolve_left (by simp)
    refine ⟨(r-c)/b,1,?_⟩
    field_simp; ring
  by_cases h : b^2-4*a*c≠0
  · exact linear_factor hp ha h hr
  have h2 : (2:ZMod p)≠0 := fun e =>
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<p)) ((CharP.cast_eq_zero_iff _ p 2).1 e)
  have he : b^2-4*a*c=0 := not_ne_iff.mp h
  let y := 4*a*r
  use (1-b*y)/(2*a),y
  dsimp [y]
  field_simp
  linear_combination -64*a^2*r^2*he

/-- The four coefficients of a scalar times a cube of a linear form. -/
def IsPureCube {K : Type*} [CommRing K] (a b c d : K) : Prop :=
  ∃ k u v, a=k*u^3 ∧ b=3*k*u^2*v ∧ c=3*k*u*v^2 ∧ d=k*v^3

/-- This includes the cases of a double and a simple projective root,
whether the simple root is at infinity or in the affine chart. -/
theorem of_not_pure_cube {p : ℕ} [Fact p.Prime] (hp : 11≤p)
    {a b c d r : ZMod p} (hc : ¬ IsPureCube a b c d) (hr : r≠0) :
    ∃ x y, form a b c d x y=r := by
  classical
  by_cases ha : a=0
  · subst a
    have bc : b≠0 ∨ c≠0 := by
      by_contra! hz
      apply hc
      exact ⟨d,0,1,by simp [hz.1,hz.2]⟩
    obtain ⟨x,y,h⟩ := linear_factor_all (c:=d) hp bc hr
    exact ⟨x,y,by unfold form; linear_combination h⟩
  by_cases root : ∃ t, form a b c d t 1=0
  · obtain ⟨t,ht⟩ := root
    let A := 3*a*t^2+2*b*t+c
    let B := 3*a*t+b
    have hf0 : a*t^3+b*t^2+c*t+d=0 := by simpa [form] using ht
    have hab : A≠0 ∨ B≠0 := by
      by_contra! hz
      obtain ⟨hA,hB⟩ := hz
      dsimp [A,B] at hA hB
      apply hc
      use a,1,-t
      exact ⟨by ring,by linear_combination hB,by linear_combination hA-2*t*hB,
        by linear_combination hf0-t*hA+t^2*hB⟩
    obtain ⟨u,v,he⟩ := linear_factor_all (c:=a) hp hab hr
    refine ⟨t*u+v,u,?_⟩
    unfold form
    dsimp [A,B] at he
    linear_combination he+u^3*hf0
  · push Not at root
    exact of_no_projective_root ha root hr

/-- A nonzero coefficient of the binary cubic's Hessian suffices. -/
theorem of_hessian {p : ℕ} [Fact p.Prime] (hp : 11≤p)
    {a b c d r : ZMod p} (hh : b^2≠3*a*c ∨ b*c≠9*a*d ∨ c^2≠3*b*d) (hr : r≠0) :
    ∃ x y, form a b c d x y=r := by
  apply of_not_pure_cube hp _ hr
  rintro ⟨k,u,v,rfl,rfl,rfl,rfl⟩
  rcases hh with h|h|h <;> apply h <;> ring

#print axioms of_not_pure_cube
#print axioms of_hessian
#print axioms nonsingular_surjective
end ThreeCubesResearch.BinaryCubicValues
