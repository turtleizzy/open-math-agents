import Dec30QCJetStep

/-! Repeated compression forbids a full leading face in characteristic nine. -/
namespace ThreeCubesResearch.QC

namespace Jet

open Polynomial

variable {R : Type*} [CommRing R] {A B G : R[X]}

theorem contract_bound (P : R[X]) : (contract 3 P).natDegree ≤ P.natDegree/3 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro N hN
  rw [coeff_contract (by decide : 3 ≠ 0)]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

variable [CharP R 9]

theorem Row.descend (hf : CubeKernel R) (r : Row A B G) :
    A.natDegree=0 ∧ B.natDegree=0 ∧ (3*G).natDegree=0 := by
  generalize he : A.natDegree+B.natDegree+G.natDegree=m
  induction m using Nat.strong_induction_on generalizing A B G with
  | h m ih =>
    by_cases hz : m=0
    · have hd : (3*G).natDegree ≤ G.natDegree := by
        simpa using (natDegree_mul_le (p:=(3:R[X])) (q:=G))
      omega
    have hm : (contract 3 A).natDegree+(contract 3 B).natDegree+
        (contract 3 G).natDegree < m := by
      have hA := contract_bound A
      have hB := contract_bound B
      have hG := contract_bound G
      omega
    obtain ⟨hA,hB,hG⟩ := ih _ hm (r.contract_row hf) rfl
    obtain ⟨ha,hb,hg⟩ := r.deriv
    have ha' := (leading r.left ha).2
    have hb' := (leading r.right hb).2
    refine ⟨by omega,by omega,?_⟩
    have h := natDegree_expand 3 (3*contract 3 G)
    rw [map_mul,map_ofNat,project hg,hG] at h
    exact h

theorem full_face (hf : CubeKernel R) {x y z : R[X]} {n h : R}
    (hn : x^3+y^3+z^3=C n)
    (hs : 3*(C h)^3=0) (hh : C h ∣ x+y+z)
    (hx : IsUnit (x+z).leadingCoeff) (hy : IsUnit (y+z).leadingCoeff)
    (hxy : IsCoprime (x+z) (y+z))
    (h₁ : IsCoprime (x+z) (x+y)) (h₂ : IsCoprime (y+z) (x+y)) :
    (x+z).natDegree=0 ∧ (y+z).natDegree=0 ∧ (3*(x+y)).natDegree=0 := by
  apply Row.descend hf
  refine ⟨hx,hy,hxy,h₁,h₂,⟨h,hs,?_⟩,⟨8*n,?_⟩⟩
  · rw [show x+z+(y+z)+(x+y)=2*(x+y+z) by ring]
    exact dvd_mul_of_dvd_right hh _
  rw [map_mul,map_ofNat]
  linear_combination 8*hn

#print axioms contract_bound
#print axioms Row.descend
#print axioms full_face

end Jet

end ThreeCubesResearch.QC
