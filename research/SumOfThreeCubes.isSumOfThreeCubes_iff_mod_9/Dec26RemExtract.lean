import Dec26RemCore
import Dec26BranchMod

/-! Recover a common parameter from any two quadratic remainders. -/
namespace ThreeCubesResearch.CuspRem
open Polynomial Branch

variable {M : ℚ} {D Z F : ℚ[X]}

theorem parameter (hf : F.natDegree=3) (hc : IsCoprime F (2*Z))
    (h : F ∣ 3*X*D^2+4*Z^3) :
    ∃ V : ℚ[X], V.natDegree<3 ∧ F ∣ Z+3*X*V^2 ∧ F ∣ D-6*X*V^3 := by
  have hc' := hc.pow_right (n:=2)
  obtain ⟨i,j,e⟩ := hc
  let V := (-D*j)%F
  have hh : V+F*((-D*j)/F)= -D*j := EuclideanDomain.mod_add_div _ _
  have hd : F ∣ D+2*Z*V :=
    ⟨D*i-2*Z*((-D*j)/F),by linear_combination 2*Z*hh-D*e⟩
  obtain ⟨a,ha⟩ := hd
  have hz : F ∣ Z+3*X*V^2 := by
    apply hc'.dvd_of_dvd_mul_left
    obtain ⟨b,hb⟩ := h
    exact ⟨b+3*X*(2*Z*V-D)*a,by linear_combination hb+3*X*(2*Z*V-D)*ha⟩
  refine ⟨V,?_,hz,?_⟩
  · rw [←hf]
    exact natDegree_mod_lt _ (by omega)
  · obtain ⟨b,hb⟩ := hz
    exact ⟨a-2*V*b,by linear_combination ha-2*V*hb⟩

private theorem same {P Q : ℚ[X]} (h : X^3-C M ∣ P-Q)
    (ha : P.natDegree≤2) (hb : Q.natDegree≤2) : P=Q := by
  apply sub_eq_zero.mp
  by_contra hh
  have ht := natDegree_le_of_dvd h hh
  rw [natDegree_X_pow_sub_C] at ht
  have hu := (natDegree_sub_le P Q).trans (max_le ha hb)
  omega

theorem recover (hm : ∀ t : ℚ, t^3≠M) (hz : Z≠0) (hZ : Z.natDegree≤2)
    (hD : D.natDegree≤2) (h : X^3-C M ∣ 3*X*D^2+4*Z^3) :
    ∃ a b c : ℚ, Z=Zpoly M a b c ∧ D=Dpoly M a b c := by
  have hi : Irreducible (X^3-C M) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [natDegree_X_pow_sub_C]
      decide
    intro t
    simpa [IsRoot,sub_eq_zero] using hm t
  have hc : IsCoprime (X^3-C M) (2*Z) := by
    apply hi.coprime_iff_not_dvd.mpr
    intro hd
    have hl := natDegree_le_of_dvd hd (mul_ne_zero (by norm_num) hz)
    rw [natDegree_X_pow_sub_C] at hl
    have hh : (2*Z).natDegree≤2 := by
      exact natDegree_mul_le.trans (by simpa using hZ)
    omega
  obtain ⟨V,hV,hv,hv'⟩ := parameter natDegree_X_pow_sub_C hc h
  obtain ⟨a,b,c,rfl⟩ := quad_repr V hV
  obtain ⟨i,hi⟩ := hv
  obtain ⟨j,hj⟩ := hv'
  unfold quad at hi hj
  refine ⟨a,b,c,same (M:=M) ?_ hZ (Zdeg ..),same (M:=M) ?_ hD (Ddeg ..)⟩
  · obtain ⟨k,hk⟩ := second_rem (C M) (C a) (C b) (C c) X
    unfold Zpoly
    exact ⟨i-3*k,by linear_combination hi-3*hk⟩
  · obtain ⟨k,hk⟩ := third_rem (C M) (C a) (C b) (C c) X
    unfold Dpoly
    exact ⟨j+6*k,by linear_combination hj+6*hk⟩

#print axioms parameter
#print axioms recover

end ThreeCubesResearch.CuspRem
