import Dec27TransferSupply
import Dec27TransferInput

/-! Transfer of the modular sum to an actual divisor of the same cubic residual. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {P M : ℕ} {b d J K Y t : ℤ} {A B : Eis}

structure Marked (b : ℤ) (P M : ℕ) (Y d : ℤ) (C : Eis) : Prop where
  input : Input b Y P
  cofactor : Good b P d
  factor : Good b P C.norm
  eq : Y^3-b=d*C.norm
  mark : C.re+C.im ≡ d [ZMOD M]

theorem Good.quotient (h : Good b P d) (ht : 0<t) (e : d=t*K) : Good b P K := by
  have hp := h.pos
  rw [e] at hp
  exact h.of_dvd (pos_of_mul_pos_right hp ht.le) ⟨t,by rw [e,mul_comm]⟩

theorem transfer (r : Range b P M) (s : Supply b P M K)
    (hj : Good b P J) (hb : Good b P B.norm)
    (w : Input b Y P) (h : J*K*B.norm∣Y^3-b) :
    ∃ d : ℤ, J∣d ∧ d∣J*K ∧ ∃ C : Eis, B∣C ∧ Marked b P M Y d C := by
  obtain ⟨u,hu⟩ := h
  have gu := w.residual.quotient (((hj.mul s.good).mul hb).pos) hu
  obtain ⟨V,hv⟩ := gu.represent
  have gbv : Good b P (B*V).norm := by rw [map_mul,hv];exact hb.mul gu
  obtain ⟨H,gh,eh⟩ := w.realize r
  obtain ⟨U,gu',⟨v,hv'⟩,hc⟩ := s.correct r gbv gh
  have gd := hj.mul (s.good.quotient gu'.pos hv')
  let C := B*V*U
  have gc : Good b P C.norm := by unfold C;rw [map_mul];exact gbv.mul gu'
  have he : Y^3-b=J*v*C.norm := by
    unfold C
    rw [map_mul,map_mul,hv,hu,hv']
    ring
  refine ⟨J*v,dvd_mul_right J _,⟨U.norm,by rw [hv'];ring⟩,C,
    dvd_mul_of_dvd_left (dvd_mul_right B V) _,w,gd,gc,he,?_⟩
  have fC : f C ≡ Y^3-b [ZMOD M] := hc.f.trans eh
  rw [f_eq,he,mul_comm (C.re+C.im),mul_comm (J*v)] at fC
  exact cancel_mod (gc.coprime r) fC

#print axioms transfer

end ThreeCubesResearch.ResidualTransfer
