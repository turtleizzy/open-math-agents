import Dec30QCFluxBranch

/-! A common denominator for four rational constants yields a scale of fixed degree. -/
namespace ThreeCubesResearch.QC

namespace Flux
open PowerSeries
open ICN.Thue (S ZS O ι ix coeff_O coeff_ι mem_O div_integral)
noncomputable section

local notation "δ" => PowerSeries.derivative ℚ


variable {l m a : ℚ} {r v w : S}

structure Clears (l m d : ℚ) : Prop where
  nonzero : d≠0
  int : C d ∈ O
  twelve : C (d/12) ∈ O
  left : C d*C l ∈ O
  right : C d*C m ∈ O
  special : C (d/(D l m).eval 0) ∈ O

private def tail (d L M z : S) :=
  (3*M^2+d^2)^2*z^5 + 24*L*M*(3*M^2+d^2)*z^4 + 24*L^2*(9*M^2+d^2)*z^3 +
  8*M*(36*L^3-d*M^2-3*d^3)*z^2 + 48*L*(3*L^3-d*M^2-d^3)*z -
  96*d*L^2*M

local macro "inside" : tactic =>
  `(tactic| repeat' first | assumption | apply O.pow_mem | apply O.add_mem | apply O.sub_mem | apply O.mul_mem | simp)

private theorem tail_mem {d L M z : S} (hd : d∈O) (hl : L∈O) (hm : M∈O)
    (hz : z∈O) : tail d L M z ∈ O := by
  unfold tail
  inside

private theorem expand (l m d : ℚ) :
    discr (C l) (C m) (C (d^8)*X) =
      C ((D l m).eval 0) + (C d)^4*X*tail (C d) (C d*C l) (C d*C m) (C (d^8)*X) := by
  have h : (D l m).eval 0 = 16*(1-4*l^3) := by simp [D,discr]
  rw [h]
  unfold discr tail
  simp only [map_pow,map_mul,map_sub,map_one,map_ofNat]
  ring

theorem Clears.scale {d : ℚ} (h : Clears l m d) : Scale l m (d^8) := by
  obtain ⟨hd,hi,ht,hl,hm,hs⟩ := h
  have hx := mem_X
  have he : 12*C (d/12)=C d := by
    rw [← map_ofNat C 12,← map_mul]
    congr 1
    ring
  have hi8 : C (d^8)∈O := by rw [map_pow]; exact O.pow_mem hi _
  let R := tail (C d) (C d*C l) (C d*C m) (C (d^8)*X)
  have hr : R∈O := tail_mem hi hl hm (O.mul_mem hi8 hx)
  refine ⟨pow_ne_zero _ hd,hi8,⟨4*C (d/12)*(C d)^15,?_,?_⟩,?_,?_,
    ⟨C (d/12)*(C d)^12*(3*C d*(C d*C m)^2+(C d)^3-4*(C d*C l)^3),?_,?_⟩,?_,
    ⟨3*C (d/12)*C (d/(D l m).eval 0)*(C d)^2*R,?_,?_⟩⟩
  · inside
  · rw [map_pow]
    linear_combination (C d)^15*he
  · have e : C l*C (d^8)^2=C d*C l*(C d)^15 := by rw [map_pow]; ring
    rw [e]
    inside
  · have e : C (d^8)*(C m+C l^2*C (d^8)*X) =
      (C d)^7*(C d*C m)+(C d)^14*(C d*C l)^2*X := by rw [map_pow]; ring
    rw [e]
    inside
  · inside
  · rw [map_pow]
    linear_combination ((C d)^12*(3*C d*(C d*C m)^2+(C d)^3-4*(C d*C l)^3))*he
  · have e : C (d^8)*C ((D l m).eval 0) =
        16*((C d)^8-4*(C d)^5*(C d*C l)^3) := by
      have hz : (D l m).eval 0 = 16*(1-4*l^3) := by simp [D,discr]
      rw [hz]
      simp only [map_pow,map_mul,map_sub,map_one,map_ofNat]
      ring
    rw [expand,mul_add,e]
    exact O.add_mem (by inside) (O.mul_mem hi8
      (O.mul_mem (O.mul_mem (O.pow_mem hi _) hx) hr))
  · inside
  · have ef : C ((D l m).eval 0)*C (d/(D l m).eval 0)=C d := by
      rw [← map_mul,mul_div_cancel₀ d (regular l m)]
    rw [expand]
    change C ((D l m).eval 0) + (C d)^4*X*R = _
    linear_combination -((C d)^3*X*R)*he -
      (12*C (d/12)*(C d)^2*X*R)*ef

#print axioms Clears.scale

end
end Flux

end ThreeCubesResearch.QC
