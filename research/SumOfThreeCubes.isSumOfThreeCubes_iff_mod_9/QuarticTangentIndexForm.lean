import QuarticTangentSquareLattice
import PrimeDenominatorForms

/-! After division on the double-base lattice the same surface admits all
twists given by an integral binary cubic of the explicitly reduced discriminant. -/
namespace ThreeCubesResearch.QuarticTangentIndexForm

open CubicPath CoprimeTangentTransfer QuarticTangentSquareLattice PrimeDenominatorForms SumOfThreeCubes

theorem of_common_content {n m z : ℤ} (hm : m ≠ 0) (P : Point ℤ) (on : On n P)
    (nums : ∀ i : Fin 3, m ∣ P i.castSucc) (den : P 3=m*z) : IsSumOfThreeCubes (n*z^3) := by
  choose w hw using nums
  refine ⟨w 0,w 1,w 2,?_⟩
  have e : P 0^3+P 1^3+P 2^3 = n*(P 3)^3 := on
  have e0 : P 0=m*w 0 := hw 0
  have e1 : P 1=m*w 1 := hw 1
  have e2 : P 2=m*w 2 := hw 2
  rw [e0,e1,e2,den] at e
  apply mul_left_cancel₀ (pow_ne_zero 3 hm) (b:=n*z^3) (c:=(w 0)^3+(w 1)^3+(w 2)^3)
  linear_combination -e

/-- For any admissible square congruence lattice, its integral denominator
cubic produces actual three-cube twists and loses M² from its discriminant. -/
theorem normalized {n a b c d M : ℤ} (h : a^3+b^3+c^3=n*d^3)
    (hm : M≠0) (pair : M ∣ a^3+b^3) (unit : IsCoprime M (b^2*d)) :
    ∃ A B C D : ℤ,
      M^2*disc A B C D = 27*n*d*(a^3+b^3)^2*(n*d^3-2*a^3)*(n*d^3-2*b^3)*(n*d^3-2*c^3) ∧
      ∀ x y : ℤ, IsSumOfThreeCubes (n*(form A B C D x y)^3) := by
  let U := d*(b^3-a^3)
  let V := -3*a*b*c^2
  let J := n*d*(n*d^3-2*c^3)
  obtain ⟨k,lattice⟩ := integral_lattice h pair unit
  let A := M*U
  let B := 3*k*U+V
  let C₀ := M*(3*k^2*U+2*k*V)
  let D₀ := U*k^3+V*k^2+J
  have expansion (x y : ℤ) : move n a b c d (M*x+k*y) y 3 =
      form (M^2*A) (M^2*B) C₀ D₀ x y := by
    rw [denominator]
    dsimp [A,B,C₀,D₀,U,V,J,form]
    ring
  have dd : M^2 ∣ D₀ := by
    have e := lattice 0 1 3
    rw [expansion] at e
    simpa [form] using e
  obtain ⟨D,dD⟩ := dd
  have cc : M^2 ∣ C₀ := by
    obtain ⟨e,ee⟩ := lattice 1 1 3
    rw [expansion] at ee
    simp only [form,one_pow,mul_one,dD] at ee
    exact ⟨e-A-B-D,by linear_combination ee⟩
  obtain ⟨C,cC⟩ := cc
  refine ⟨A,B,C,D,?_,?_⟩
  · have ld := lattice_discriminant U V 0 J M k
    have sd := scalar_discriminant A B C D (M^2)
    have hA : M^3*U=M^2*A := by dsimp [A]; ring
    have hB : M^2*(3*k*U+V)=M^2*B := rfl
    have hC : M*(3*k^2*U+2*k*V+0)=M^2*C := by simpa only [add_zero] using cC
    have hD : U*k^3+V*k^2+0*k+J=M^2*D := by simpa only [zero_mul,add_zero] using dD
    rw [hA,hB,hC,hD,sd] at ld
    have raw : disc U V 0 J = _ := denominator_discriminant h
    rw [← raw]
    apply mul_left_cancel₀ (pow_ne_zero 6 hm)
    linear_combination ld
  · intro x y
    apply of_common_content (m:=M^2) (pow_ne_zero 2 hm) (move n a b c d (M*x+k*y) y) (move_on h _ _)
      (fun i => lattice x y i.castSucc)
    rw [expansion,cC,dD]
    unfold form
    ring

/-- Removing the full double base factor gives a symmetric discriminant. -/
theorem full_pair {n a b c d : ℤ} (h : a^3+b^3+c^3=n*d^3)
    (ab : a^3+b^3≠0) (unit : IsCoprime (a^3+b^3) (b^2*d)) :
    ∃ A B C D : ℤ,
      disc A B C D = 27*n*d*(n*d^3-2*a^3)*(n*d^3-2*b^3)*(n*d^3-2*c^3) ∧
      ∀ x y : ℤ, IsSumOfThreeCubes (n*(form A B C D x y)^3) := by
  obtain ⟨A,B,C,D,eq,all⟩ := normalized h ab (dvd_refl _) unit
  refine ⟨A,B,C,D,?_,all⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 ab)
  linear_combination eq

#print axioms normalized
#print axioms full_pair
end ThreeCubesResearch.QuarticTangentIndexForm
