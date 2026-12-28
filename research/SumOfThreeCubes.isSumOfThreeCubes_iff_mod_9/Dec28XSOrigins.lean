import Dec28XSTangentPair
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Substituting zero in identities with independent variables. -/
namespace ThreeCubesResearch.XS.Sparse
open Finset MvPolynomial

variable {ι : Type*} [Fintype ι] {s : ι → ℚ_[2]} {U V W n : ℤ}
    {f g h : ι → ℤ} {a b c d : ℚ_[2]}

noncomputable def origin (U : ℤ) (f : ι → ℤ) (s : ι → ℚ_[2]) : ℚ_[2] :=
  U + ∑ i, (f i:ℚ_[2])*s i

noncomputable def formPoly (R : Type*) [CommRing R] (U : ℤ) (f : ι → ℤ) :
    MvPolynomial ι R := (U:MvPolynomial ι R) + ∑ i, (f i:MvPolynomial ι R)*X i

theorem form_value (R : Type*) [CommRing R] [Algebra R ℚ_[2]]
    (U : ℤ) (f : ι → ℤ) (s : ι → ℚ_[2]) :
    aeval s (formPoly R U f)=origin U f s := by
  simp [formPoly,origin]

theorem form_zero (R : Type*) [CommRing R] [Algebra R ℚ_[2]] (U : ℤ) (f : ι → ℤ) :
    aeval (fun _ => (0:ℚ_[2])) (formPoly R U f)=U := by
  simp [formPoly]

theorem form_deriv (R : Type*) [CommRing R] (U : ℤ) (f : ι → ℤ) (i : ι) :
    pderiv i (formPoly R U f)=f i := by
  classical
  simp only [formPoly,map_add,map_sum,Derivation.map_intCast,pderiv_mul,pderiv_X,
    zero_mul,zero_add]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  · intro j _ ne
    simp [Pi.single_eq_of_ne ne]

theorem zero_origin (ind : AlgebraicIndependent ℚ s)
    (eq : origin U f s ^ 3 + origin V g s ^ 3 + origin W h s ^ 3=n) : Represented n := by
  have e : formPoly ℚ U f ^ 3 + formPoly ℚ V g ^ 3 + formPoly ℚ W h ^ 3=n := by
    apply (algebraicIndependent_iff_injective_aeval.mp ind)
    simpa only [map_add,map_pow,map_intCast,form_value] using eq
  have hz := congrArg (aeval (fun _ => (0:ℚ_[2]))) e
  simp only [map_add,map_pow,map_intCast,form_zero] at hz
  exact ⟨U,V,W,by exact_mod_cast hz⟩

theorem erase_origin (ind : AlgebraicIndependent ℚ s)
    (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) (hc : IsAlgebraic ℚ c)
    (hd : IsAlgebraic ℚ d)
    (eq : a*origin U f s+b*origin V g s+c*origin W h s=d) :
    a*U+b*V+c*W=d := by
  let K := algebraicClosure ℚ ℚ_[2]
  let aa : K := ⟨a,mem_algebraicClosure_iff.mpr ha⟩
  let bb : K := ⟨b,mem_algebraicClosure_iff.mpr hb⟩
  let cc : K := ⟨c,mem_algebraicClosure_iff.mpr hc⟩
  let dd : K := ⟨d,mem_algebraicClosure_iff.mpr hd⟩
  have e : C aa*formPoly K U f+C bb*formPoly K V g+C cc*formPoly K W h=C dd := by
    apply algebraicIndependent_iff_injective_aeval.mp ind.algebraicClosure
    simp only [K,map_add,map_mul,aeval_C,form_value]
    exact eq
  have hz := congrArg (aeval (fun _ => (0:ℚ_[2]))) e
  simp only [map_add,map_mul,aeval_C,form_zero] at hz
  exact hz

theorem erase_difference (ind : AlgebraicIndependent ℚ s)
    {x y : ℚ_[2]} {m l : ℤ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y)
    (eq : m*(y-origin V g s)=l*(x-origin U f s)) :
    m*(y-V)=l*(x-U) := by
  have he : (l:ℚ_[2])*origin U f s+(-(m:ℚ_[2]))*origin V g s+0*origin U f s=
      l*x-m*y := by linear_combination eq
  have er := erase_origin ind (isAlgebraic_intCast _) (isAlgebraic_intCast _).neg
    (isAlgebraic_zero) (((isAlgebraic_intCast _).mul hx).sub
      ((isAlgebraic_intCast _).mul hy)) he
  linear_combination er

#print axioms zero_origin
#print axioms erase_origin
end ThreeCubesResearch.XS.Sparse
