import Dec28CycloEnergy
import Dec28CycloShift
import Dec28CycloError
import Dec28CycloQuadratic

/-! The root equation supplies both size estimates with constants independent of the row. -/
namespace ThreeCubesResearch.CycloGap

def Rmax (P D G i : ℤ) := weight (2*i*G*P^2) ((2*i-3)*G*P*D) (2*i*G*D^2)

structure Envelope (P D A G i n l B : ℤ) : Prop where
  pos : 1≤B
  main : |12*P*D^2*l^3|≤B
  J : Jmax P D A G i n l≤B
  R : Rmax P D G i≤B

theorem envelope_exists (P D A G i n l : ℤ) : ∃ B : ℤ, Envelope P D A G i n l B :=
  ⟨max (max 1 |12*P*D^2*l^3|) (max (Jmax P D A G i n l) (Rmax P D G i)),by
    constructor <;> omega⟩

variable {P D A G i n l N p r W x K t B : ℤ}

theorem R_bound (P D G i : ℤ) (hp : p≠0) : R P D G i p^2≤Rmax P D G i*p^4 := by
  rw [show R P D G i p=2*i*G*P^2+((2*i-3)*G*P*D)*p+2*i*G*D^2*p^2 by unfold R;ring]
  exact quadratic hp _ _ _

theorem Row.estimate (s : Seed P D A G n l)
    (h : Row P D A G i n l N p r W x K t) (b : Envelope P D A G i n l B)
    (hr : 1≤r) (hp : 2*|P|≤|p|) (hg : 2*r≤|p|) (hl : 6*B≤|p|) :
    |E P D p W| ≤ 3*|p| *t^2 ∧ |p| *t^2 ≤ 8*B*|E P D p W| := by
  have pos := b.pos
  have pp : p≠0 := by rintro rfl;norm_num at hl;omega
  have sq := shift_square h.quad s.D0 hr hp hg
  have he : E P D p W≠0 := abs_pos.mp (lt_of_lt_of_le (sq_pos_of_ne_zero pp) sq)
  have hs := mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide : (12:ℤ)≠0) s.P0)
    (pow_ne_zero 2 s.D0)) (pow_ne_zero 3 s.l0)
  refine energy (rewrite_residual (h.cancel s he)) he hs pos b.main ?_ ?_ ?_
  · have u := b.J
    exact (J_bound P D A G i n l hr (by omega) sq).trans (by gcongr)
  · have u := b.R
    have q : p^4≤E P D p W^2 := by
      rw [show p^4=(p^2)^2 by ring,←sq_abs (E P D p W)]
      gcongr
    refine (R_bound P D G i pp).trans ?_
    calc
      _ ≤ B*p^4 := by gcongr
      _ ≤ _ := by gcongr
  apply le_trans _ sq
  rw [←sq_abs p, pow_two]
  gcongr

#print axioms Row.estimate

end ThreeCubesResearch.CycloGap
