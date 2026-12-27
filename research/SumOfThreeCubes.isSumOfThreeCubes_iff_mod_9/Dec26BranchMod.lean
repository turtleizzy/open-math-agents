import Dec26BranchGenus
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic.ComputeDegree

/-! Extract the square and cube with the same root at the three branch values. -/
namespace ThreeCubesResearch.Branch
open Polynomial

variable {M : ℚ} {F A B : ℚ[X]}

theorem simultaneous (hf : F.natDegree=3) (hb : IsCoprime F B)
    (h : F ∣ A^2-B^3) :
    ∃ D : ℚ[X], D.natDegree<3 ∧ F ∣ D^2-B ∧ F ∣ D^3-A := by
  have hb2 := hb.pow_right (n:=2)
  obtain ⟨m,n,e⟩ := hb
  let D := A*n % F
  have hh : D + F*(A*n/F)=A*n := EuclideanDomain.mod_add_div (A*n) F
  have eq : F ∣ D*B-A := by
    refine ⟨-(A*m+B*(A*n/F)),?_⟩
    linear_combination B*hh + A*e
  obtain ⟨j,hj⟩ := eq
  have hsq : F ∣ D^2-B := by
    apply hb2.dvd_of_dvd_mul_left
    obtain ⟨k,hk⟩ := h
    refine ⟨k+(D*B+A)*j,?_⟩
    linear_combination hk+(D*B+A)*hj
  refine ⟨D,?_,hsq,?_⟩
  · rw [←hf]
    exact natDegree_mod_lt _ (by omega)
  · obtain ⟨k,hk⟩ := hsq
    refine ⟨D*k+j,?_⟩
    linear_combination D*hk+hj

noncomputable def quad (x y z : ℚ) : ℚ[X] := C x+C y*X+C z*X^2

theorem quad_repr (D : ℚ[X]) (hd : D.natDegree<3) :
    ∃ x y z : ℚ, D=quad x y z := by
  refine ⟨D.coeff 0,D.coeff 1,D.coeff 2,?_⟩
  simpa [Finset.sum_range_succ,quad] using D.as_sum_range_C_mul_X_pow' hd

theorem coeffs {a b c d e f : ℚ}
    (h : X^3-C M ∣ quad a b c-quad d e f) :
    a=d ∧ b=e ∧ c=f := by
  have eq : quad a b c=quad d e f := by
    apply sub_eq_zero.mp
    by_contra hn
    have hl := natDegree_le_of_dvd h hn
    rw [natDegree_X_pow_sub_C] at hl
    have hu : (quad a b c-quad d e f).natDegree≤2 := by
      unfold quad
      compute_degree!
    omega
  have h0 := congrArg (fun t : ℚ[X] => t.coeff 0) eq
  have h1 := congrArg (fun t : ℚ[X] => t.coeff 1) eq
  have h2 := congrArg (fun t : ℚ[X] => t.coeff 2) eq
  simp [quad,coeff_C] at h0 h1 h2
  exact ⟨h0,h1,h2⟩

noncomputable def cubic (a p q b : ℚ) : ℚ[X] := quad (a^3) p q + C (b^3)*X^3

theorem split_branch {a b c p q : ℚ} (hn : ∀ t : ℚ, t^3≠M)
    (hb : quad (a^2) c (b^2) ≠ 0)
    (h : X^3-C M ∣ cubic a p q b ^ 2 - quad (a^2) c (b^2) ^ 3) :
    ∃ x y z : ℚ,
      a^2=x^2+2*M*y*z ∧ c=2*x*y+M*z^2 ∧ b^2=y^2+2*x*z ∧
      a^3+M*b^3=x^3+M*(y^3+6*x*y*z)+M^2*z^3 ∧
      p=3*(x^2*y+M*x*z^2+M*y^2*z) ∧ q=3*(x^2*z+x*y^2+M*y*z^2) := by
  have hi : Irreducible (X^3-C M) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [natDegree_X_pow_sub_C]
      decide
    · intro t
      simpa [IsRoot,sub_eq_zero] using hn t
  have hc : IsCoprime (X^3-C M) (quad (a^2) c (b^2)) := by
    apply hi.coprime_iff_not_dvd.mpr
    intro hd
    have hl := natDegree_le_of_dvd hd hb
    rw [natDegree_X_pow_sub_C] at hl
    have hu : (quad (a^2) c (b^2)).natDegree≤2 := by
      unfold quad
      compute_degree!
    omega
  obtain ⟨D,hD,hs,ht⟩ := simultaneous natDegree_X_pow_sub_C hc h
  obtain ⟨x,y,z,rfl⟩ := quad_repr D hD
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := ht
  have he : X^3-C M ∣ quad (a^2) c (b^2) -
      quad (x^2+2*M*y*z) (2*x*y+M*z^2) (y^2+2*x*z) := by
    refine ⟨C (2*y*z)+C (z^2)*X-i,?_⟩
    unfold quad at hi ⊢
    simp only [map_add,map_mul,map_pow,map_ofNat] at hi ⊢
    linear_combination -hi
  have hf : X^3-C M ∣ quad (a^3+M*b^3) p q -
      quad (x^3+M*(y^3+6*x*y*z)+M^2*z^3)
        (3*(x^2*y+M*x*z^2+M*y^2*z)) (3*(x^2*z+x*y^2+M*y*z^2)) := by
    refine ⟨C (y^3+6*x*y*z-b^3)+C (3*x*z^2+3*y^2*z)*X+C (3*y*z^2)*X^2+
      C (z^3)*(X^3+C M)-j,?_⟩
    unfold cubic quad at hj
    unfold quad
    simp only [map_add,map_mul,map_sub,map_pow,map_ofNat] at hj ⊢
    linear_combination -hj
  obtain ⟨e1,e2,e3⟩ := coeffs he
  exact ⟨x,y,z,e1,e2,e3,coeffs hf⟩

#print axioms simultaneous
#print axioms split_branch

end ThreeCubesResearch.Branch
