import Dec30QCFluxFix
import Dec30QCFluxMatrix

/-! An integral small branch and inverse units after clearing a fixed set of denominators. -/
namespace ThreeCubesResearch.QC

namespace Flux
open PowerSeries
open ICN.Thue (S ZS O ι ix coeff_O coeff_ι mem_O div_integral)
noncomputable section

local notation "δ" => PowerSeries.derivative ℚ


variable {l m a : ℚ} {r v w : S}

structure Scale (l m a : ℚ) : Prop where
  nonzero : a≠0
  int : C a ∈ O
  const : ∃ h ∈ O, 3*h=(C a)^2
  linear : C l*(C a)^2∈O
  quad : C a*(C m+(C l)^2*C a*X)∈O
  cube : ∃ h ∈ O, 12*h=(C a)^2*(3*(C m)^2+1-4*(C l)^3)
  den : C a*discr (C l) (C m) (C a*X)∈O
  sqrt : ∃ h ∈ O, discr (C l) (C m) (C a*X)=C ((D l m).eval 0)*(1+4*X*h)

structure Branch (l m a : ℚ) (r v w : S) : Prop where
  root : cubic (C l) (C m) (C a*X) r 1=0
  root_zero : constantCoeff r=0
  int : r∈O
  vin : v∈O
  win : w∈O
  grad : slope (C l) (C m) (C a*X) r 1*v=12
  sq : w^2*discr (C l) (C m) (C a*X)=C ((D l m).eval 0)
  slope_int : slope (C l) (C m) (C a*X) r 1∈O
  left_int : C a*vecP (C l) (C m) (C a*X) r∈O
  right_int : vecQ (C l) (C m) (C a*X) r∈O
  inv : ∃ h ∈ O, w*h=1

theorem Scale.branch (s : Scale l m a) : ∃ r v w : S, Branch l m a r v w := by
  obtain ⟨k,hk,ek⟩ := s.const
  obtain ⟨c,hc,ec⟩ := s.cube
  obtain ⟨j,hj,ej⟩ := s.sqrt
  obtain ⟨y,hy,w,hw,ey,ey'⟩ := square_series hj
  let A := C l*(C a)^2
  let B := C a*(C m+(C l)^2*C a*X)
  have ha : A∈O := s.linear
  have hb : B∈O := s.quad
  obtain ⟨R,hR,e⟩ := fixed (O.neg_mem (O.mul_mem hk (O.pow_mem mem_X 2)))
    (O.mul_mem ha mem_X) (O.neg_mem hb) (O.neg_mem (O.mul_mem hc mem_X))
  let r := C a*X*R
  let H := -(A*X)+2*B*R+3*c*X*R^2
  have hH : H∈O := O.add_mem (O.add_mem (O.neg_mem (O.mul_mem ha mem_X))
      (O.mul_mem (O.mul_mem (by simp) hb) hR))
    (O.mul_mem (O.mul_mem (O.mul_mem (by simp) hc) mem_X) (O.pow_mem hR 2))
  obtain ⟨v,hv,ev⟩ := unit_series hH
  have grad : slope (C l) (C m) (C a*X) r 1=12*(1+X*H) := by
    unfold slope r H A B
    linear_combination -3*X^2*R^2*ec
  refine ⟨r,v,w,?_,?_,O.mul_mem (O.mul_mem s.int mem_X) hR,hv,hw,?_,?_,?_,?_,?_,y,hy,?_⟩
  · unfold cubic r
    linear_combination -12*C a*X*e - 4*C a*X^3*ek - C a*X^3*R^3*ec
  · simp [r]
  · rw [grad,mul_assoc,ev,mul_one]
  · rw [ej,← ey']
    calc
      _ = C ((D l m).eval 0)*(y*w)^2 := by ring
      _ = _ := by rw [ey,one_pow,mul_one]
  · rw [grad]
    exact O.mul_mem (by simp) (O.add_mem O.one_mem (O.mul_mem mem_X hH))
  · have eq : C a*vecP (C l) (C m) (C a*X) r = 12*B + 36*c*X*R := by
      unfold r B vecP
      linear_combination -3*X*R*ec
    rw [eq]
    exact O.add_mem (O.mul_mem (by simp) hb)
      (O.mul_mem (O.mul_mem (O.mul_mem (by simp) hc) mem_X) hR)
  · have eq : vecQ (C l) (C m) (C a*X) r =
        24*(1-A*X^2)+36*B*X*R+36*c*X^2*R^2 := by
      unfold r B A vecQ
      linear_combination -3*X^2*R^2*ec
    rw [eq]
    exact O.add_mem (O.add_mem
      (O.mul_mem (by simp) (O.sub_mem O.one_mem (O.mul_mem ha (O.pow_mem mem_X 2))))
      (O.mul_mem (O.mul_mem (O.mul_mem (by simp) hb) mem_X) hR))
      (O.mul_mem (O.mul_mem (O.mul_mem (by simp) hc) (O.pow_mem mem_X 2)) (O.pow_mem hR 2))
  · rw [mul_comm,ey]

#print axioms Scale.branch

end
end Flux

end ThreeCubesResearch.QC
