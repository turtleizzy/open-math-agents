import Dec29ICNThueDivided

/-! Integral solutions of contractive equations in the power series ring. -/
namespace ThreeCubesResearch.QC

namespace Flux
open PowerSeries
open ICN.Thue (S ZS O ι ix coeff_O coeff_ι mem_O div_integral)
noncomputable section

local notation "δ" => PowerSeries.derivative ℚ

theorem mem_X : (X:S) ∈ O := ix ▸ mem_O X

theorem of_coeff {r : S} (h : ∀ i : ℕ, ∃ n : ℤ, coeff i r=n) : r ∈ O := by
  choose a ha using h
  refine ⟨PowerSeries.mk a,?_⟩
  ext i
  rw [coeff_ι,coeff_mk,ha]

theorem contract (F : S → S) (hi : ∀ r ∈ O, F r ∈ O)
    (hc : ∀ (r s : S) (j : ℕ), X^j ∣ r-s → X^(j+1) ∣ F r-F s) :
    ∃ r ∈ O, F r=r := by
  have hm (n : ℕ) : F^[n] 0 ∈ O := by
    induction n with
    | zero => exact O.zero_mem
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hi _ ih
  have hd (x y : S) (k : ℕ) : X^k ∣ F^[k] x-F^[k] y := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' F _ y]
      exact hc _ _ k ih
  let r := PowerSeries.mk fun i => coeff i (F^[i+1] 0)
  have stab (k : ℕ) : X^k ∣ r-F^[k] 0 := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show i+1≤k by omega)
    have eq := X_pow_dvd_iff.mp (hd 0 (F^[m] 0) (i+1)) i (by omega)
    rw [map_sub,hm,Function.iterate_add_apply]
    unfold r
    rw [coeff_mk,← map_sub]
    exact eq
  refine ⟨r,of_coeff ?_,?_⟩
  · intro i
    unfold r
    rw [coeff_mk]
    exact coeff_O (hm (i+1)) i
  ext i
  have he := X_pow_dvd_iff.mp (hc _ _ i (stab i)) i (by omega)
  rw [map_sub,← Function.iterate_succ_apply' F i 0] at he
  unfold r at *
  rw [coeff_mk]
  exact sub_eq_zero.mp he

theorem fixed {a b c d : S} (ha : a ∈ O) (hb : b ∈ O) (hc : c ∈ O) (hd : d ∈ O) :
    ∃ r ∈ O, a + X*(b*r+c*r^2+d*r^3)=r := by
  apply contract (fun r => a + X*(b*r+c*r^2+d*r^3))
  · intro r hr
    exact O.add_mem ha (O.mul_mem mem_X (O.add_mem
      (O.add_mem (O.mul_mem hb hr) (O.mul_mem hc (O.pow_mem hr 2)))
      (O.mul_mem hd (O.pow_mem hr 3))))
  intro r s j h
  obtain ⟨e,he⟩ := h
  refine ⟨e*(b+c*(r+s)+d*(r^2+r*s+s^2)),?_⟩
  rw [pow_succ]
  linear_combination X*(b+c*(r+s)+d*(r^2+r*s+s^2))*he

theorem unit_series {a : S} (ha : a ∈ O) :
    ∃ w ∈ O, (1+X*a)*w=1 := by
  obtain ⟨w,hw,h⟩ := fixed O.one_mem (O.neg_mem ha) O.zero_mem O.zero_mem
  exact ⟨w,hw,by linear_combination -h⟩

theorem square_series {a : S} (ha : a ∈ O) :
    ∃ v ∈ O, ∃ w ∈ O, v*w=1 ∧ v^2=1+4*X*a := by
  obtain ⟨r,hr,h⟩ := fixed ha O.zero_mem (O.neg_mem O.one_mem) O.zero_mem
  have hm : 2*r∈O := O.mul_mem (by simp) hr
  obtain ⟨w,hw,he⟩ := unit_series hm
  exact ⟨_,O.add_mem O.one_mem (O.mul_mem mem_X hm),w,hw,he,
    by linear_combination -4*X*h⟩

#print axioms contract
#print axioms fixed
#print axioms unit_series
#print axioms square_series

end
end Flux

end ThreeCubesResearch.QC
