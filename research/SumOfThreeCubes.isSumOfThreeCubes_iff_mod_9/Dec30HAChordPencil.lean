import Dec30HAChoice
import SquarefreeCubicPositive
import UniformFirstBaseFree
import CubicCancellation
import UniformAllTargets

/-! Retain the rational tangent plane while extracting the irreducible pencil. -/
namespace ThreeCubesResearch.HA

open CubicPath TangentPencil PrimeDenominatorForms TangentLifts BinaryFamilies TangentAtInfinity
open SumOfThreeCubes UniformPrimeProgressions
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n R : ℤ} {P A B C D : Point ℤ}

structure PlanePencil (n : ℤ) (P A B C D : Point ℤ) (R : ℤ) : Prop where
  hd : P 3 ≠ 0
  center : On n P
  ha : A 3 ≠ 0
  cop : IsCoprime (A 3) (D 3)
  irr : Irreducible (polynomial (A 3) (B 3) (C 3) (D 3))
  on : ∀ x y : ℤ, On n (atBinary A B C D x y)
  tangent : ∀ x y : ℤ, mix n P (atBinary A B C D x y)=0
  hR : R ≠ 0
  bound : ∀ u v k : ℤ, IsCoprime u v → k ∣ atBinary A B C D u v 3 →
    ∀ i : Fin 3, k ∣ atBinary A B C D u v i.castSucc → k ∣ R

theorem tangent_third {V : Point ℤ} (hp : On n P) (hv : mix n P V = 0) :
    mix n P (third n P V) = 0 := by
  have eq : mix n P (third n P V)=surface n V*mix n P P-3*mix n V P*mix n P V := by
    simp only [mix,third]
    ring
  have self : mix n P P = 0 := by
    unfold On at hp
    unfold mix
    linear_combination hp
  rw [eq,self,hv]; ring

theorem plane_pencil (ok : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (hNI : ¬IsSumOfThreeCubes n) : ∃ P A B C D R, PlanePencil n P A B C D R := by
  have nz : n ≠ 0 := by intro z;subst n;exact hNI ⟨0,0,0,by norm_num⟩
  obtain ⟨P,_,hp,hd,h6M,hp0,h01,h02,h12,hprim,hc,_⟩ :=
    centers_of_base UniformProjection.first_base_free n nz ok 1 (by decide) 1 ⟨0,1,by ring⟩
  have nzP : P 3 ≠ 0 := by intro c; simp [c] at hd
  have h6 : IsCoprime (P 3) 6 := h6M.of_mul_left_left.symm
  obtain ⟨U,V,A,g,h,hU,hu3,hF,hV,hgh,hA,hA6,hUV⟩ :=
    BinaryFamilies.primitive_directions n P hp hprim h6 hc
  have ha : A 3 ≠ 0 := by
    intro e
    have bad : IsCoprime (0:ℤ) 6 := e ▸ hA6
    norm_num [Int.isCoprime_iff_gcd_eq_one] at bad
  obtain ⟨W,hW,hAW,hw⟩ := independent_lift ha hp0 nzP hU hu3 hF hV hUV
  obtain ⟨B,C,D,he,hon,hcop⟩ := normalized_tangents hp hU hW hgh hA hA6 hAW
  have hirr : Irreducible (polynomial (A 3) (B 3) (C 3) (D 3)) := by
    apply irred_of_nonzero ha
    intro x y hy hz
    apply pencil_nonzero hp hU hW hu3 h01 h02 h12 hw x (6*y) (mul_ne_zero (by decide) hy)
    rw [he]
    change g*form (A 3) (B 3) (C 3) (D 3) x y=0
    rw [hz,mul_zero]
  obtain ⟨_,sep⟩ := CubicCancellation.coordinate_coprime hNI A B C D ha hcop hirr hon
  obtain ⟨R,hR,bound⟩ := CubicCancellation.bound_of_coordinates A B C D ha sep
  refine ⟨P,A,B,C,D,R,nzP,hp,ha,hcop,hirr,hon,?_,hR,bound⟩
  intro x y
  have e := tangent_third hp (V:=lin x (6*y) U W) (by rw [mix_lin,hU,hW];ring)
  rw [he] at e
  have gn : g≠0 := by intro z; simp [z] at hgh
  apply (mul_eq_zero.mp (show g*mix n P (atBinary A B C D x y)=0 from ?_)).resolve_left gn
  exact (show g*mix n P (atBinary A B C D x y)=
      mix n P (scale g (atBinary A B C D x y)) by simp only [mix,scale];ring).trans e

#print axioms plane_pencil

end
end ThreeCubesResearch.HA
