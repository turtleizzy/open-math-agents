import Dec30NXSlope

/-! Exchange rows at every signed level congruent to one or minus one modulo nine. -/

namespace ThreeCubesResearch.NX
open ICN

set_option maxHeartbeats 2000000

namespace Exchange
open Real

structure Short (n x c H j : ℤ) : Prop where
  signed : 0<n*c
  positive : 0<j
  center : 0<H
  row : Dec27GE.Row n x c (H^2-4*j)
  output : ∃ y z : ℤ, y+z=c ∧ y-z=H ∧ x^3+y^3+z^3=n+3*c*j
  gap : (H-1)^2 < H^2-4*j ∧ H^2-4*j < H^2
  error_bound : (8*rho+9)*log j ≤ (rho+3)*log H+72
  pair_bound : (8*rho+9)*log (|c|:ℤ) ≤ (2*rho+3)*log H+75
  total_bound : (8*rho+9)*log (3*((|c|:ℤ):ℝ)*(j:ℝ)) ≤ (3*rho+6)*log H+147

variable {n x₀ c₀ t B w r A j₀ : ℤ}

theorem Data.short (h : Data n B t w r A) :
    Short n (x t w r) (c B w) A (j B w) := by
  obtain ⟨k,_,ek,rw₀,sol⟩ := h.row
  have eq : k=j B w := by omega
  subst k
  obtain ⟨cp,jp,_⟩ := h.upper
  obtain ⟨e,f,g⟩ := h.estimates
  exact ⟨mul_pos h.hn cp,jp,lt_of_lt_of_le (by have := h.basis.1;omega) h.lower.2,
    rw₀,sol,h.narrow,e,by rwa [abs_of_pos cp],by rwa [abs_of_pos cp]⟩

theorem Short.flip (h : Short n x₀ c₀ A j₀) : Short (-n) (-x₀) (-c₀) A j₀ := by
  obtain ⟨y,z,e,f,g⟩ := h.output
  refine ⟨by simpa using h.signed,h.positive,h.center,
    ⟨by simpa using h.row.1,?_⟩,⟨-z,-y,by omega,by omega,?_⟩,
    h.gap,h.error_bound,by simpa using h.pair_bound,by simpa using h.total_bound⟩
  · linear_combination -h.row.2
  linear_combination -g

theorem unit_rows (h9 : 9 ∣ n^2-1) (Z : ℤ) :
    ∃ x₁ c₁ H j₁ : ℤ, Z<H ∧ Short n x₁ c₁ H j₁ := by
  have a : n≠0 := by intro e;rw [e] at h9;norm_num at h9
  obtain ⟨B,t,p,z⟩ := supply (abs_pos.mpr a) (by rwa [sq_abs]) Z
  obtain ⟨w,r,A,h⟩ := p.data
  have lt := lt_of_lt_of_le z h.lower.2
  rcases lt_or_gt_of_ne a with hn|hn
  · rw [abs_of_neg hn] at h
    have d := h.short.flip
    rw [neg_neg] at d
    exact ⟨_,_,A,_,lt,d⟩
  rw [abs_of_pos hn] at h
  exact ⟨_,_,A,_,lt,h.short⟩

#print axioms Data.short
#print axioms Short.flip
#print axioms unit_rows

end Exchange

end ThreeCubesResearch.NX
