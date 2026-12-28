import Mathlib

/-! Twisted Hesse incidences and a distinguished linear factor of the product of pair sums. -/

namespace ThreeCubesResearch.IDHesse

variable {n L D E S : ℤ}

theorem relax (q : D^3 - n*L^3 - 3*S*D*L = 1) :
    S^3 - (S^3 - n*D^3 + n^2*L^3 + 3*n*S*D*L) = n := by
  linear_combination n*q

theorem split (q : D^3 - n*L^3 - 3*S*D*L = 1) :
    L^3*(S^3-n) = (S*L-D+1)*((S*L)^2+(D-1)*S*L+D^2+D+1) := by
  linear_combination q

theorem companion (q : D^3 - n*L^3 - 3*S*D*L = 1) :
    ∃ E, D*E = n*L^3+1 ∧ 3*S*L = D^2-E ∧
         (L ∣ D^2+D+1 → L ∣ D+E+1 ∧ L ∣ E^2+E+1) := by
  refine ⟨D^2-3*S*L, by linear_combination q, by ring, ?_⟩
  intro hL
  obtain ⟨u,hu⟩ := hL
  constructor
  · exact ⟨u-3*S, by linear_combination hu⟩
  · refine ⟨(D^2-3*S*L-D)*(u-3*S)+u, ?_⟩
    linear_combination (D^2-3*S*L-D+1)*hu

theorem product (h : D*E=n*L^3+1) (hs : 3*S*L=D^2-E) :
    9*L^3*(S^3-n)=(S*L-D+1)*((D^2-E)^2+3*(D-1)*(D^2-E)+9*(D^2+D+1)) := by
  linear_combination 9*h + ((S*L-D+1)*(D^2-E+3*S*L+3*(D-1))-9*D)*hs

#print axioms split
#print axioms relax
#print axioms companion
#print axioms product

end ThreeCubesResearch.IDHesse
