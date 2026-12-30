import Dec30NXDGapLocal

/-! Obstructions at each prime where the level has valuation two. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace DGap

variable {p h n c : ℤ}

def Away (p c : ℤ) : Prop := ∀ u : ℤ, ¬p∣c-3*u^2

def Stops (n p : ℤ) : Prop := ∃ c j : ℤ, n=p^2*c+p^3*j ∧ Away p c

theorem Stops.transfer (s : Stops n p) {m : ℤ} (h : n ≡ m [ZMOD p^3]) : Stops m p := by
  obtain ⟨c,j,e,d⟩ := s
  obtain ⟨t,k⟩ := h.dvd
  exact ⟨c,j+t,by linear_combination e+k,d⟩

theorem Stops.valuation (s : Stops n p) (i : p≠0) : p^2∣n ∧ ¬p^3∣n := by
  obtain ⟨c,j,e,d⟩ := s
  refine ⟨⟨c+p*j,by rw [e]; ring⟩,?_⟩
  rintro ⟨r,b⟩
  apply d 0
  refine ⟨r-j,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 i)
  linear_combination b-e

theorem Local.factor (s : Local n h) (g : Stops n p) (i : Prime p) (j : ¬p∣3)
    (k : p∣h) : p^2∣h ∧ ¬p^3∣h ∧ ¬∃ t : ℤ, h=t^2 := by
  obtain ⟨x,y,z,rfl,v⟩ := s _ (pow_ne_zero 3 i.ne_zero)
  have g' := g.transfer v
  obtain ⟨w,b⟩ := g'.valuation i.ne_zero
  obtain ⟨d,a,e⟩ := gap_valuation i j w b k rfl
  refine ⟨a,e,?_⟩
  rintro ⟨t,f⟩
  rw [f] at k
  obtain ⟨r,rfl⟩ := i.dvd_of_dvd_pow k
  obtain ⟨c,l,u,o⟩ := g'
  exact o _ (gap_q_square u d f rfl i.ne_zero)

#print axioms Local.factor

end DGap

end ThreeCubesResearch.NX
