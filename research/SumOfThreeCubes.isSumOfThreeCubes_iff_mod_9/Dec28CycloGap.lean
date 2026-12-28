import Dec28CycloRange
import Dec28CycloConstants

/-! The fixed-seed obstruction and its consequence for the quadratic growth regime. -/
namespace ThreeCubesResearch.CycloGap

variable {P D A G n l : ℤ}

/-- At fixed coefficients a coherent pair of root choices requires
a factor r at least of order |p|^(2/3), once r exceeds a fixed bound. -/
theorem obstruction (s : Seed P D A G n l) (i N : ℤ) :
    ∃ C : ℤ, 4≤C ∧ ∀ p r W x K t : ℤ, Row P D A G i n l N p r W x K t →
      C^8<r → p^2≤C^16*r^3 := by
  obtain ⟨B,b⟩ := envelope_exists P D A G i n l
  obtain ⟨C,hc,lim⟩ := constants P D (alpha P D A l) (beta P D G i)
    (gamma P D G i n) N (k P D G) (scale B D) (max (2*|P|) (6*B))
  refine ⟨C,lim.base,?_⟩
  intro p r W x K t h hr
  by_contra! hp
  obtain ⟨d,f,g⟩ := force_size lim.base hr hp
  have a : 2*|P|≤|p| := by omega
  have v : 6*B≤|p| := by omega
  have sq := shift_square h.quad s.D0 d a f
  have p0 : p≠0 := by rintro rfl;norm_num at f;omega
  have e := abs_pos.mp (lt_of_lt_of_le (sq_pos_of_ne_zero p0) sq)
  obtain ⟨u,w⟩ := h.compare s b d a f v
  obtain ⟨z,hz⟩ := h.linear_cong s e
  have hk : k P D G≠0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by decide : (6:ℤ)≠0) s.G0) (pow_ne_zero 4 s.P0)) s.D0
  have h0 : 0<scale B D := lt_of_lt_of_le (by decide) (scale_pos b.pos D)
  exact impossible lim s.D0 hk h0 hr hp u w h.quad hz h.back

theorem bounded (s : Seed P D A G n l) (i N b : ℤ) :
    ∃ H : ℤ, ∀ p r W x K t : ℤ, Row P D A G i n l N p r W x K t →
      r^2≤b*|p| → r≤H := by
  obtain ⟨C,hc,h⟩ := obstruction s i N
  refine ⟨max (C^8) (b^2*C^16),?_⟩
  intro p r W x K t q y
  by_cases a : r≤C^8
  · exact a.trans (le_max_left _ _)
  have hr : C^8<r := lt_of_not_ge a
  have rp : 0<r := (show 0≤C^8 by positivity).trans_lt hr
  have he := h p r W x K t q hr
  apply le_max_of_le_right
  apply le_of_mul_le_mul_right _ (show 0<r^3 by positivity)
  calc
    _ = (r^2)^2 := by ring
    _ ≤ (b*|p|)^2 := by gcongr
    _ = b^2*p^2 := by rw [mul_pow,sq_abs]
    _ ≤ b^2*(C^16*r^3) := by gcongr
    _ = _ := by ring

#print axioms obstruction
#print axioms bounded

end ThreeCubesResearch.CycloGap
