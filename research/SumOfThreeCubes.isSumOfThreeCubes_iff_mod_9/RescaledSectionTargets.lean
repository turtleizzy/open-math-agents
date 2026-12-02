import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Tactic

/-! Finiteness of the squarefree targets of a rational section with a finite
pole, after clearing the bounded content of its homogeneous polynomials. -/
namespace ThreeCubesResearch.RescaledSectionTargets
open Polynomial Set

/-- Squarefreeness bounds the base denominator, the scaling integer, and the
specialized pole polynomial simultaneously. -/
theorem divisors_multiplier {n L h a b q : ℤ} (sf : Squarefree n)
    (eq : L*n=h^3*a*b^2*q^3) : b∣L ∧ h∣L ∧ q∣L := by
  have all : (b*h*q)*(b*h*q)∣L*n := ⟨h*a*q,by rw [eq]; ring⟩
  have d := sf.dvd_of_squarefree_of_mul_dvd_mul_left all
  exact ⟨(show b∣b*h*q from ⟨h*q,by ring⟩).trans d,
    (show h∣b*h*q from ⟨b*q,by ring⟩).trans d,(dvd_mul_left q (b*h)).trans d⟩

/-- Each fixed nonzero b gives a nonconstant one-variable pole polynomial.
This forces the set of squarefree outputs to be finite. -/
theorem finite_multiplier (L : ℤ) (hn : L≠0) (Q : ℤ → ℤ[X])
    (deg : ∀ b : ℤ, b≠0 → (Q b).natDegree≠0) :
    {n : ℤ | Squarefree n ∧ ∃ h a b : ℤ, L*n=h^3*a*b^2*((Q b).eval a)^3}.Finite := by
  classical
  let S := Icc (-|(L)|) |(L)|
  have fs : S.Finite := Set.finite_Icc _ _
  have mem {v : ℤ} (h : v∣L) : v∈S := by
    have h' := Int.natAbs_le_of_dvd_ne_zero h hn
    have ab : |v|≤|L| := by simpa only [← Int.natCast_natAbs] using
      (show (v.natAbs:ℤ)≤((L).natAbs:ℤ) by exact_mod_cast h')
    exact abs_le.mp ab
  let B := S \ {0}
  have fb : B.Finite := fs.sdiff
  let params (b : ℤ) := (Q b).eval ⁻¹' S
  have fa (b : ℤ) (hb : b∈B) : (params b).Finite := by
    have nz : b≠0 := hb.2
    let := (Q b).tendstoCofinite_of_natDegree_ne_zero (deg b nz)
    exact Filter.TendstoCofinite.finite_preimage _ fs
  let value (b a h : ℤ) := (h^3*a*b^2*((Q b).eval a)^3)/(L)
  have all := fb.biUnion (fun b hb => (fa b hb).biUnion (fun a _ => fs.image (value b a)))
  apply all.subset
  rintro n ⟨sf,h,a,b,eq⟩
  obtain ⟨bb,hh,qq⟩ := divisors_multiplier sf eq
  have nz : b≠0 := by
    rintro rfl
    simp only [zero_pow (by decide : 2≠0),mul_zero,zero_mul] at eq
    exact sf.ne_zero ((mul_eq_zero.mp eq).resolve_left hn)
  have out : value b a h=n := by
    dsimp [value]
    rw [←eq,mul_comm]
    exact Int.mul_ediv_cancel _ hn
  have hit : n∈(value b a) '' S := ⟨h,mem hh,out⟩
  exact mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨⟨mem bb,nz⟩,mem_iUnion.mpr
    ⟨a,mem_iUnion.mpr ⟨mem qq,hit⟩⟩⟩⟩


theorem divisors {n L h a b q : ℤ} (sf : Squarefree n)
    (eq : L^3*n=h^3*a*b^2*q^3) : b∣L^3 ∧ h∣L^3 ∧ q∣L^3 := divisors_multiplier sf eq

theorem squarefree_finite (L : ℤ) (hn : L≠0) (Q : ℤ → ℤ[X])
    (deg : ∀ b : ℤ, b≠0 → (Q b).natDegree≠0) :
    {n : ℤ | Squarefree n ∧ ∃ h a b : ℤ, L^3*n=h^3*a*b^2*((Q b).eval a)^3}.Finite :=
  finite_multiplier (L^3) (pow_ne_zero _ hn) Q deg

/-- Primitive parameter pairs combine the integral Bézout identities on the
two charts of the projective line into one constant multiplier. -/
theorem combine_charts {a b C D : ℤ} {j k : ℕ} (cop : IsCoprime a b)
    (P : Fin 3 → ℤ) (U V : Fin 3 → ℤ)
    (x : ∑ i, U i*P i=C*a^j) (y : ∑ i, V i*P i=D*b^k) :
    ∃ W : Fin 3 → ℤ, ∑ i, W i*P i=C*D := by
  obtain ⟨r,s,bez⟩ := (show IsCoprime (a^j) (b^k) from cop.pow_left.pow_right)
  refine ⟨fun i => r*D*U i+s*C*V i,?_⟩
  simp only [Fin.sum_univ_three] at x y ⊢
  linear_combination r*D*x+s*C*y+C*D*bez

/-- Arbitrary rational scalings of each point are allowed. A fixed ideal
certificate and a pole away from infinity give finitely many squarefree targets. -/
theorem fixed_squarefree_multiplier (L c : ℤ) (hn : L≠0) (hc : c≠0) (Q : ℤ → ℤ[X])
    (deg : ∀ b : ℤ, b≠0 → (Q b).natDegree≠0) (P : ℤ → ℤ → Fin 3 → ℤ)
    (level : ∀ a b, ∑ i, (P a b i)^3=a*b^2*((Q b).eval a)^3)
    (cert : ∀ a b, IsCoprime a b → ∃ W : Fin 3 → ℤ, ∑ i, W i*P a b i=L) :
    {n : ℤ | Squarefree n ∧ ∃ (a b : ℤ) (s : ℚ) (v : Fin 3 → ℤ), IsCoprime a b ∧
      (∀ i, (v i:ℚ)=s*(P a b i:ℚ)) ∧ ∑ i, (v i)^3=c*n}.Finite := by
  apply (finite_multiplier (L^3*c) (mul_ne_zero (pow_ne_zero _ hn) hc) Q deg).subset
  rintro n ⟨sf,a,b,s,v,cop,ev,en⟩
  obtain ⟨W,ew⟩ := cert a b cop
  let h := ∑ i, W i*v i
  have he : (h:ℚ)=s*L := by
    dsimp [h]
    rw [←ew]
    simp only [Fin.sum_univ_three,Int.cast_add,Int.cast_mul,ev]
    ring
  refine ⟨sf,h,a,b,?_⟩
  rw [show h^3*a*b^2*((Q b).eval a)^3=h^3*(a*b^2*((Q b).eval a)^3) by ring,← level a b,mul_assoc (L^3) c n,← en]
  apply (Int.cast_injective (α:=ℚ))
  push_cast
  simp only [Fin.sum_univ_three,ev,he]
  ring

theorem homogeneous_rescalings (L : ℤ) (hn : L≠0) (Q : ℤ → ℤ[X])
    (deg : ∀ b : ℤ, b≠0 → (Q b).natDegree≠0) (P : ℤ → ℤ → Fin 3 → ℤ)
    (level : ∀ a b, ∑ i, (P a b i)^3=a*b^2*((Q b).eval a)^3)
    (cert : ∀ a b, IsCoprime a b → ∃ W : Fin 3 → ℤ, ∑ i, W i*P a b i=L) :
    {n : ℤ | Squarefree n ∧ ∃ (a b : ℤ) (s : ℚ) (v : Fin 3 → ℤ), IsCoprime a b ∧
      (∀ i, (v i:ℚ)=s*(P a b i:ℚ)) ∧ ∑ i, (v i)^3=n}.Finite := by
  simpa only [one_mul] using fixed_squarefree_multiplier L 1 hn one_ne_zero Q deg P level cert

#print axioms divisors_multiplier
#print axioms finite_multiplier
#print axioms fixed_squarefree_multiplier
#print axioms combine_charts
#print axioms homogeneous_rescalings

#print axioms divisors
#print axioms squarefree_finite
end ThreeCubesResearch.RescaledSectionTargets
