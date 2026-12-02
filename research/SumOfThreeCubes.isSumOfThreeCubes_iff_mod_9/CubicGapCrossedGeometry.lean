import CubicGapCrossedReturn
import CubicGapIntegralElimination

/-! Specialization of the arithmetic elimination theorem to the six actual
crossed chords of an integral binary cubic pencil. -/
namespace ThreeCubesResearch.CubicGapCrossedGeometry
open CubicPath TangentPencil CubicGapCrossedReturn
open CubicGapIntegralElimination

abbrev Coefficients := Point (Point ℤ)
abbrev Perm := Equiv.Perm (Fin 3)

def chart {R : Type*} [CommRing R] (F : Coefficients) (x y : R) : Point R :=
  atBinary (fun i => (F 0 i:R)) (fun i => (F 1 i:R))
    (fun i => (F 2 i:R)) (fun i => (F 3 i:R)) x y

def inputs {R : Type*} [CommRing R] (F : Coefficients) (s t : ℤ) (x y : R) : R :=
  chart F (x+s) (y+t) 3 * chart F (x-s) (y-t) 3

def output {R : Type*} [CommRing R] (F : Coefficients) (n s t : ℤ) (x y : R) (σ : Perm) : R :=
  chord (n:R) (chart F (x+s) (y+t)) (permute σ (chart F (x-s) (y-t))) 3

def polar {R : Type*} [CommRing R] (F : Coefficients) (s t : ℤ) (x y : R) : R :=
  (3*(F 0 3:R)*s+(F 1 3:R)*t)*x^2+
    2*((F 1 3:R)*s+(F 2 3:R)*t)*x*y+((F 2 3:R)*s+3*(F 3 3:R)*t)*y^2

section Maps
variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)

private theorem map_chart (F : Coefficients) (x y : R) :
    φ ∘ chart F x y=chart F (φ x) (φ y) := by funext i; simp [chart,atBinary]
private theorem map_chord (n : R) (P Q : Point R) :
    φ ∘ chord n P Q=chord (φ n) (φ ∘ P) (φ ∘ Q) := by funext i; simp [chord,mix]
private theorem map_perm (σ : Perm) (P : Point R) :
    φ ∘ permute σ P=permute σ (φ ∘ P) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change φ (permute σ P 3)=permute σ (φ ∘ P) 3
    simp
  · simp

@[simp] theorem map_inputs (F : Coefficients) (s t : ℤ) (x y : R) :
    φ (inputs F s t x y)=inputs F s t (φ x) (φ y) := by
  have h (x y : R) : φ (chart F x y 3)=chart F (φ x) (φ y) 3 := congrFun (map_chart φ F x y) 3
  simp [inputs,h]

@[simp] theorem map_output (F : Coefficients) (n s t : ℤ) (x y : R) (σ : Perm) :
    φ (output F n s t x y σ)=output F n s t (φ x) (φ y) σ := by
  have h := congrFun (map_chord φ (n:R) (chart F (x+s) (y+t)) (permute σ (chart F (x-s) (y-t)))) 3
  simpa only [Function.comp_apply,map_perm,map_chart,map_add,map_sub,map_intCast,output] using h

@[simp] theorem map_polar (F : Coefficients) (s t : ℤ) (x y : R) :
    φ (polar F s t x y)=polar F s t (φ x) (φ y) := by simp [polar,map_ofNat]
end Maps

theorem congr_output (F : Coefficients) (n s t m x y u v : ℤ)
    (hx : x≡u [ZMOD m]) (hy : y≡v [ZMOD m]) (σ : Perm) :
    output F n s t x y σ≡output F n s t u v σ [ZMOD m] := by
  rw [←Int.modEq_natAbs] at hx hy ⊢
  apply (ZMod.intCast_eq_intCast_iff _ _ _).1
  have h := map_output (Int.castRingHom (ZMod m.natAbs)) F n s t x y σ
  have h' := map_output (Int.castRingHom (ZMod m.natAbs)) F n s t u v σ
  simpa only [Int.coe_castRingHom] using
    h.trans ((congrArg₂ (fun xx yy : ZMod m.natAbs => output F n s t xx yy σ)
      ((ZMod.intCast_eq_intCast_iff ..).mpr hx) ((ZMod.intCast_eq_intCast_iff ..).mpr hy)).trans h'.symm)

private abbrev Poly := MvPolynomial (Fin 2) ℤ

/-- The sole geometric input is that a point on the chosen affine conic over
a characteristic-zero field cannot be simultaneously an input pole and an
output pole. It suffices to check this individually for the six permutations. -/
theorem six_bound (F : Coefficients) (n s t h : ℤ)
    (empty : ∀ (K : Type) [Field K] [CharZero K] (x y : K) (σ : Perm),
      inputs F s t x y=0 → output F n s t x y σ=0 → polar F s t x y=h → False) :
    ∃ R : ℤ, 0<R ∧ ∀ x y : ℤ, polar F s t x y=h → ∀ σ : Perm, ∀ p : ℤ,
      p∣inputs F s t x y → p∣output F n s t x y σ → p∣R := by
  let X : Poly := MvPolynomial.X 0
  let Y : Poly := MvPolynomial.X 1
  have each (σ : Perm) := conic_bound (inputs F s t X Y) (output F n s t X Y σ) (polar F s t X Y-h)
    (by
      intro K _ _ f old new level
      apply empty K (f X) (f Y) σ
      · simpa only [map_inputs] using old
      · simpa only [map_output] using new
      · exact sub_eq_zero.mp (by simpa only [map_sub,map_intCast,map_polar] using level))
  choose r rp bound using each
  refine ⟨∏ σ, r σ,Finset.prod_pos (by simpa using rp),?_⟩
  intro x y eqn σ p po pn
  let e := MvPolynomial.eval ![x,y]
  have ex : e X=x := by simp [e,X]
  have ey : e Y=y := by simp [e,Y]
  have dv := bound σ e p (by simp [ex,ey,eqn]) (by simpa [ex,ey] using po)
    (by simpa [ex,ey] using pn)
  exact dv.trans (Finset.dvd_prod_of_mem r (Finset.mem_univ σ))

/-- Before the Pell level is fixed, algebraicity of the levels of simultaneous
old/new zeros gives one concrete nonzero polynomial controlling every fiber. -/
theorem six_exceptional_levels (F : Coefficients) (n s t : ℤ)
    (bad : ∀ (K : Type) [Field K] [CharZero K] (x y : K) (σ : Perm),
      inputs F s t x y=0 → output F n s t x y σ=0 → IsAlgebraic ℤ (polar F s t x y)) :
    ∃ B : Polynomial ℤ, B≠0 ∧ ∀ x y p : ℤ, ∀ σ : Perm,
      p∣inputs F s t x y → p∣output F n s t x y σ → p∣B.eval (polar F s t x y) := by
  let X : Poly := MvPolynomial.X 0
  let Y : Poly := MvPolynomial.X 1
  have each (σ : Perm) := exceptional_levels (inputs F s t X Y) (output F n s t X Y σ) (polar F s t X Y)
    (by
      intro K _ _ f old new
      rw [map_polar]
      exact bad K (f X) (f Y) σ (by simpa only [map_inputs] using old) (by simpa only [map_output] using new))
  choose B bn bound using each
  refine ⟨∏ σ, B σ,Finset.prod_ne_zero_iff.mpr (by simpa using bn),?_⟩
  intro x y p σ po pn
  let e := MvPolynomial.eval ![x,y]
  have ex : e X=x := by simp [e,X]
  have ey : e Y=y := by simp [e,Y]
  have dv := bound σ e p (by simpa [ex,ey] using po) (by simpa [ex,ey] using pn)
  simp only [Polynomial.eval_prod]
  apply Dvd.dvd.trans _ (Finset.dvd_prod_of_mem (fun i => (B i).eval (polar F s t x y)) (Finset.mem_univ σ))
  simpa [ex,ey] using dv

#print axioms six_exceptional_levels

/-- The chosen good level and exact clean seed give arbitrarily large, mutually
coprime, fixed-gap input denominators. None of their prime factors survives
in the denominator of any of the six crossed secants. -/
theorem returns_from_empty (F : Coefficients) (n s t u v : ℤ)
    (nf : CubicGapOrbit.Nonvanishing (F 0 3) (F 1 3) (F 2 3) (F 3 3))
    (pos : 0<CubicGapDirections.hessian (F 0 3) (F 1 3) (F 2 3) (F 3 3) s t)
    (ns : ¬IsSquare (CubicGapDirections.hessian (F 0 3) (F 1 3) (F 2 3) (F 3 3) s t))
    (nz : u≠0 ∨ v≠0)
    (content : polar F s t u v-3*chart F s t 3≠0)
    (gap : polar F s t u v+chart F s t 3≠0)
    (prim : CubicGapReturn.PrimitivePair (F 0 3) (F 1 3) (F 2 3) (F 3 3) u v s t)
    (clean : ∀ σ : Perm, IsCoprime (inputs F s t u v) (output F n s t u v σ))
    (empty : ∀ (K : Type) [Field K] [CharZero K] (x y : K) (σ : Perm),
      inputs F s t x y=0 → output F n s t x y σ=0 → polar F s t x y=(polar F s t u v:ℤ) → False)
    (H : ℤ) :
    ∃ x y : ℤ, CubicGapReturn.PrimitivePair (F 0 3) (F 1 3) (F 2 3) (F 3 3) x y s t ∧
      polar F s t x y=polar F s t u v ∧
      H < |chart F (x+s) (y+t) 3| ∧ H < |chart F (x-s) (y-t) 3| ∧
      abs (|chart F (x+s) (y+t) 3|-|chart F (x-s) (y-t) 3|)=2*|polar F s t u v+chart F s t 3| ∧
      ∀ σ : Perm, IsCoprime (inputs F s t x y) (output F n s t x y σ) := by
  obtain ⟨R,rp,bound⟩ := six_bound F n s t (polar F s t u v) empty
  have pair (x y : ℤ) : old (chart F) s t x y=inputs F s t x y := by simp [old,input,inputs,sub_eq_add_neg]
  have out (x y : ℤ) (σ : Perm) : crossed (chart F) n s t x y σ 3=output F n s t x y σ := by
    simp [crossed,input,output,sub_eq_add_neg]
  have pol (x y : ℤ) : CubicGapDirections.polar (F 0 3) (F 1 3) (F 2 3) (F 3 3) s t x y=polar F s t x y := rfl
  have pden (x y : ℤ) : chart F x y 3=PrimeDenominatorForms.form (F 0 3) (F 1 3) (F 2 3) (F 3 3) x y := rfl
  have result := return_all (n:=n) (chart F) pden nf pos ns nz content gap rp
    (by simpa only [pair,out] using clean)
    (by intro m x y hx hy σ; rw [out,out]; exact congr_output F n s t m x y u v hx hy σ)
    (by
      intro x y lev σ q _ h₁ h₂
      apply bound x y lev σ q
      · simpa only [pair] using h₁
      · simpa only [out] using h₂) prim H
  simpa only [pair,out,input,pol,pden,sub_eq_add_neg] using result

#print axioms returns_from_empty
#print axioms six_bound
#print axioms congr_output

end ThreeCubesResearch.CubicGapCrossedGeometry
