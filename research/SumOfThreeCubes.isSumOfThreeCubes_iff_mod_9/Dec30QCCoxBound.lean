import Dec30QCCoxArms
import Dec30QCSolidFamily
import Dec30QCSolidReserve
import Dec26GridCriterion

/-! Bounded reduction of a lattice seed with chosen prime avoidance. -/
namespace ThreeCubesResearch.QC

namespace Cox

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary
open Flag.Solid

def bound (n m : ℤ) := 34992*(8*|n|)^4*m^6*twistBound n

theorem reduce (U : Vec Eis) {k : ℤ} (hk : 0 < k) :
    ∃ V, let J := shift U k V
         NormGrid.size J.r ≤ k ∧ NormGrid.size J.s ≤ k ∧ NormGrid.size J.t ≤ k := by
  have elem (A : Eis) : ∃ a, NormGrid.size (A+(k:Eis)*a) ≤ k := by
    obtain ⟨a,h₁,h₂⟩ := square_box hk A
    exact ⟨a,max_le (by rw [abs_le];omega) (by rw [abs_le];omega)⟩
  obtain ⟨a,ha⟩ := elem U.r
  obtain ⟨b,hb⟩ := elem U.s
  obtain ⟨c,hc⟩ := elem U.t
  exact ⟨⟨a,b,c⟩,ha,hb,hc⟩

theorem bounded {n m d : ℤ} (hn : n ≠ 0) (hm : 0 < m) (hd : 0 < d)
    (hd' : d ≤ twistBound n) {J : Vec Eis}
    (h : NormGrid.size J.r ≤ d*m ∧ NormGrid.size J.s ≤ d*m ∧ NormGrid.size J.t ≤ d*m)
    {q : Eis} (eq : d^5*q.norm=(N (n:Eis) J).norm) :
    q.norm ≤ bound n m := by
  obtain ⟨s,hs,hlo,hhi⟩ := scale_exists |n| (by have := abs_pos.mpr hn; omega)
  have hs' : 0 < s := by omega
  have ht : 0 < s*(d*m) := by positivity
  have a : d*m ≤ s*(d*m) := le_mul_of_one_le_left (by positivity) hs
  have hJ : Small J s (s*(d*m)) := by
    exact ⟨h.1.trans (a.trans (le_mul_of_one_le_left ht.le (by omega))),
      h.2.1.trans a,mul_le_mul_of_nonneg_left h.2.2 hs'.le⟩
  have hB := (R_box hs hlo ht hJ).bound hs hlo
  apply le_of_mul_le_mul_left _ (pow_pos hd 5)
  rw [eq,←norm_R]
  calc
    _ ≤ 6*(18*s^2*(s*(d*m))^2)^3 := (le_abs_self _).trans hB
    _ = d^5*(34992*(s^3)^4*m^6*d) := by ring
    _ ≤ d^5*(34992*(8*|n|)^4*m^6*twistBound n) := by gcongr

#print axioms reduce
#print axioms bounded

end Cox

end ThreeCubesResearch.QC
