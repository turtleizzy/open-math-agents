import Dec30QCRatData
import Dec30QCIncClear

/-! The hard residues force a further factor of three in the centered shift. -/
namespace ThreeCubesResearch.QC

namespace Center

namespace Data

variable {n p b c d k v w y u : ℤ}

private theorem residue (z : ℤ) :
    z^3%9=0 ∨ z^3%9=1 ∨ z^3%9=8 := by
  have h₀ : ∀ x : Fin 9, (x.val:ℤ)^3%9=0 ∨ (x.val:ℤ)^3%9=1 ∨ (x.val:ℤ)^3%9=8 :=
    by decide
  have h := h₀ ⟨(z%9).toNat,by omega⟩
  dsimp only at h
  have hu : z%9 ≡ z [ZMOD 9] := Int.emod_emod _ _
  have hw : (z%9)^3%9=z^3%9 := hu.pow 3
  rw [Int.toNat_of_nonneg (by omega),hw] at h
  exact h

theorem v3 (hn : Hard n) (hi : Data n p b c d k v w y u) : ¬3 ∣ v := by
  intro hv
  have hp : (3:ℤ) ∣ p := by
    apply Int.prime_three.dvd_of_dvd_pow (n:=2)
    apply (show IsCoprime (3:ℤ) 2 from Int.prime_three.coprime_iff_not_dvd.mpr
      (by decide)).dvd_of_dvd_mul_left
    rw [show 2*p^2=d^3*v-3*(b*c*k) by linear_combination hi.level]
    exact dvd_sub (dvd_mul_of_dvd_right hv _) (dvd_mul_right _ _)
  have hc : c^3%9 ≠ 0 := by
    intro h
    apply Int.prime_three.not_isUnit
    exact hi.pc.isUnit_of_dvd' hp (Int.prime_three.dvd_of_dvd_pow (n:=3) (by omega))
  have hm : (9:ℤ) ∣ b^3-n*c^3 := by rw [← hi.input];exact mul_dvd_mul hp hv
  have hb := residue b
  unfold Hard at hn
  rcases residue c with h|h|h
  · contradiction
  · have h₁ : 9 ∣ b^3-n := by
      rw [show b^3-n=b^3-n*c^3+n*(c^3-1) by ring]
      exact dvd_add hm (dvd_mul_of_dvd_right (by omega) _)
    omega
  · have h₁ : 9 ∣ b^3+n := by
      rw [show b^3+n=b^3-n*c^3+n*(c^3+1) by ring]
      exact dvd_add hm (dvd_mul_of_dvd_right (by omega) _)
    omega

theorem det_form (hi : Data n p b c d k v w y u) :
    J n p b c d k v=b^2*k^2*v+3*p*n*c*(p^2+b*c*k)-3*n*c*b^3*d^3 := by
  unfold J
  linear_combination -3*n*c*p*hi.level-3*n*c*d^3*hi.input

set_option maxHeartbeats 560000

theorem centered (hi : Data n p b c d k v w y u) :
    3*d*J n p b c d k v*y=k^3*v^2+3*p^2*n*(3*p^2+5*b*c*k)-
      3*n*d^3*(b*c*k*v-3*p*n*c^3) := by
  apply mul_left_cancel₀ (pow_ne_zero 3 hi.bp)
  linear_combination J n p b c d k v*hi.pair+p*(3*p^2+4*b*c*k)*hi.weight+
    (b*k*v-3*p*n*c^2)*hi.det_form+3*p^2*n*(b*c*k)*hi.input

theorem k3 (hn : Hard n) (hi : Data n p b c d k v w y u) : 3 ∣ k := by
  apply Int.prime_three.dvd_of_dvd_pow (n:=3)
  apply (show IsCoprime 3 (v^2) from (Int.prime_three.coprime_iff_not_dvd.mpr
    (hi.v3 hn)).pow_right).dvd_of_dvd_mul_right
  refine ⟨d*J n p b c d k v*y-p^2*n*(3*p^2+5*b*c*k)+n*d^3*(b*c*k*v-3*p*n*c^3),?_⟩
  linear_combination -hi.centered

#print axioms v3
#print axioms centered
#print axioms k3

end Data

end Center

end ThreeCubesResearch.QC
