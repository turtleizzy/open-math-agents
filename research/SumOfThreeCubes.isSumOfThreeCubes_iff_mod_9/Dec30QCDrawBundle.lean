import Dec30QCDrawRare
import Dec30QCDrawGuard
import Dec30QCDrawClip

/-! Assigning slope samples to the prime factors of a prescribed modulus. -/
namespace ThreeCubesResearch.QC

open Stride FX.Mesh

namespace Draw

open Finset

variable {m : ℤ} {A : Anchor m} {L : ℕ}

def bundle (A : Anchor m) (L : ℕ) : Pack A where
  P := L.primeFactors.filter fun p => ¬ p ∣ A.B
  good _ e := ⟨(Nat.mem_primeFactors.mp (mem_filter.mp e).1).1,(mem_filter.mp e).2⟩

theorem included (A : Anchor m) (L : ℕ) : rad L ∣ A.B*(bundle A L).G := by
  have t := Nat.mul_pos A.pos (bundle A L).pos
  apply (Nat.prod_primeFactors_dvd_iff t.ne').mpr
  intro p e
  refine Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp e).1,?_,t.ne'⟩
  by_cases d : p ∣ A.B
  · exact dvd_mul_of_dvd_left d _
  have u : p ∈ (bundle A L).P := mem_filter.mpr ⟨e,d⟩
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem id u) _

theorem sampled (h : 0 < L) (w : (bundle A L).Plan) (x : (bundle A L).Sample (L^2)) :
    ∃ T, (L:ℤ)^2 ∣ cube T-m ∧ Aligned ((L:ℤ)^2) A.c (w.u x) (w.v x) T := by
  have t : ((L^2:ℕ):ℤ) ∣ ((A.B:ℤ)*(bundle A L).G)^(L*2) := by
    have u := pow_dvd_pow_of_dvd (support_power (included A L) h) 2
    rw [← pow_mul] at u
    exact_mod_cast u
  obtain ⟨v,p,e⟩ := (w.shift x).build t
  rw [Nat.cast_pow] at p e
  exact ⟨v,p.dvd,e⟩

theorem funds (m c : ℤ) (Q : ℕ) : ∃ C : ℝ, (Q:ℝ) ≤ C ∧ Budget m c C := by
  refine ⟨max (Q:ℝ) (max (99*(c:ℝ)^2)
    (max (192*(c:ℝ)^4*|(m:ℝ)|) (2*|(m:ℝ)| * (c:ℝ)^2))),le_max_left ..,?_⟩
  constructor
  · exact (le_max_left ..).trans (le_max_right ..)
  · exact ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)
  exact ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)

#print axioms sampled
#print axioms funds

end Draw

end ThreeCubesResearch.QC
