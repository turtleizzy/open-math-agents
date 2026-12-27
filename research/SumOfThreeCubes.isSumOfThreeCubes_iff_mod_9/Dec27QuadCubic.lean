import Dec27QuadBound
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! A cubic with nonsquare discriminant has a simple root over the prime field.
We work with the Frobenius permutation of all three geometric roots. -/
namespace ThreeCubesResearch.CubicStep.Quad
open Polynomial
noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p]

theorem to_field (ι : ZMod p →+* K) (x : K) (h : frobenius K p x=x) :
    ∃ y, ι y=x :=
  RingHom.mem_fieldRange.mp ((bot_le : (⊥ : Subfield K)≤ι.fieldRange)
    ((Subfield.mem_bot_iff_pow_eq_self K p).mpr h))

private theorem cycle {x y z : K} (φ : K →+* K)
    (h : ∀ u, u=x ∨ u=y ∨ u=z → (φ u=x ∨ φ u=y ∨ φ u=z) ∧ φ u≠u)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    φ ((x-y)*(x-z)*(y-z))=(x-y)*(x-z)*(y-z) := by
  obtain ⟨h1,hx⟩ := h x (by simp)
  obtain ⟨h2,hy⟩ := h y (by simp)
  obtain ⟨h3,hz⟩ := h z (by simp)
  have e := φ.injective.ne xy
  have f := φ.injective.ne xz
  have g := φ.injective.ne yz
  simp only [map_mul,map_sub]
  have b : φ y=x ∨ φ y=z := h2.imp_right (fun t => t.resolve_left hy)
  have c : φ z=x ∨ φ z=y := h3.imp_right (fun t => t.resolve_right hz)
  rcases h1.resolve_left hx with h1|h1
  · have hc := c.resolve_right (fun hc => f (h1.trans hc.symm))
    have hb := b.resolve_left (fun hb => g (hb.trans hc.symm))
    rw [h1,hb,hc]
    ring
  · have hb := b.resolve_right (fun hb => e (h1.trans hb.symm))
    have hc := c.resolve_left (fun hc => g (hb.trans hc.symm))
    rw [h1,hb,hc]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/oeis-a212320.R1.H2.R1.lean#L79-L169 (via LTS Wiki)
-- Generalizes the Frobenius argument there for X^3-X-1 to arbitrary coefficients.
theorem geometric [IsAlgClosed K] (ι : ZMod p →+* K) (P : Cubic (ZMod p))
    (ha : P.a≠0) (h : ¬IsSquare P.discr) :
    ∃ x, P.a*x^3+P.b*x^2+P.c*x+P.d=0 := by
  obtain ⟨x,y,z,eq⟩ := (Cubic.splits_iff_roots_eq_three (φ:=ι) ha).mp
    (IsAlgClosed.splits _)
  have hd : P.discr≠0 := by intro e;apply h;rw [e];exact ⟨0,by simp⟩
  obtain ⟨xy,xz,yz⟩ := (Cubic.discr_ne_zero_iff_roots_ne ha eq).mp hd
  let φ := frobenius K p
  have fix (a : ZMod p) : φ (ι a)=ι a := by
    rw [show φ=frobenius K p from rfl,frobenius_def,←map_pow,ZMod.pow_card]
  have iff (u : K) : (u=x ∨ u=y ∨ u=z) ↔ ι P.a*u^3+ι P.b*u^2+ι P.c*u+ι P.d=0 := by
    have hn : (Cubic.map ι P).a≠0 := (map_ne_zero ι).mpr ha
    have e := Cubic.mem_roots_iff (Cubic.ne_zero_of_a_ne_zero hn) u
    rw [eq] at e
    simpa [Cubic.map] using e
  by_contra no
  have cy : φ ((x-y)*(x-z)*(y-z))=(x-y)*(x-z)*(y-z) := by
    refine cycle φ ?_ xy xz yz
    intro u hu
    have h0 := (iff u).mp hu
    constructor
    · apply (iff _).mpr
      simpa only [map_add,map_mul,map_pow,fix,map_zero] using congrArg φ h0
    intro he
    obtain ⟨v,hv⟩ := to_field ι u he
    refine no ⟨v,ι.injective ?_⟩
    simpa only [map_add,map_mul,map_pow,hv,map_zero] using h0
  obtain ⟨v,ev⟩ := to_field ι _ cy
  apply h
  refine ⟨P.a*P.a*v,ι.injective ?_⟩
  rw [Cubic.discr_eq_prod_three_roots ha eq]
  simp only [map_mul,ev]
  ring

theorem simple (P : Cubic (ZMod p)) (ha : P.a≠0) (h : ¬IsSquare P.discr) :
    ∃ x, P.a*x^3+P.b*x^2+P.c*x+P.d=0 ∧ 3*P.a*x^2+2*P.b*x+P.c≠0 := by
  obtain ⟨x,hx⟩ := geometric (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) P ha h
  refine ⟨x,hx,?_⟩
  intro hc
  have cd : P.c= -(3*P.a*x^2+2*P.b*x) := by linear_combination hc
  have dd : P.d= -(P.a*x^3+P.b*x^2+P.c*x) := by linear_combination hx
  apply h
  refine ⟨0,?_⟩
  unfold Cubic.discr
  rw [dd,cd]
  ring

#print axioms simple
end
end ThreeCubesResearch.CubicStep.Quad
