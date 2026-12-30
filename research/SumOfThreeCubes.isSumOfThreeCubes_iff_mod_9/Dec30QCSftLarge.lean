import Dec30QCSftLocal

/-! Large values in one fixed progression lie strictly between consecutive cubes. -/
namespace ThreeCubesResearch.QC

namespace Sft

open CubicPath PrimeDenominatorForms CubicValueCRT

variable {n b k m t s : ℤ} {p : ℕ}

def core (k s t : ℤ) := t+(k^2-2*k-1)*s
def loss (k s : ℤ) := 3*((k^2-2*k-1)^2-(3*k+1))*s^2
def bias (k s : ℤ) := ((k^2-2*k-1)^3+1)*s^3

theorem gap_eq (k s t : ℤ) :
    G k t s = core k s t^3-loss k s*t-bias k s := by
  unfold G core loss bias
  ring

theorem large_coef (hk : 8 ≤ |k|) :
    1 ≤ k^2-2*k-1 ∧ 3*k+1 < (k^2-2*k-1)^2 := by
  have u : k ≤ -8 ∨ 8 ≤ k := by rw [le_abs] at hk; omega
  have v : 1 ≤ k^2-2*k-1 := by rcases u with a|a <;> nlinarith
  have w : 3*k+1 < k^2-2*k-1 := by rcases u with a|a <;> nlinarith
  exact ⟨v, w.trans_le (by nlinarith)⟩

theorem gap (hk : 8 ≤ |k|) (hs : 0 < s) (ht : loss k s+bias k s < t) :
    t ≤ core k s t ∧ (core k s t-1)^3 < G k t s ∧ G k t s < core k s t^3 := by
  obtain ⟨v,w⟩ := large_coef hk
  have l : 0 < loss k s := by
    unfold loss
    exact mul_pos (mul_pos (by decide) (sub_pos.mpr w)) (by positivity)
  have b : 0 < bias k s := by
    unfold bias
    exact mul_pos (add_pos (pow_pos (by omega) _) (by decide)) (by positivity)
  have p : 1 ≤ t := by omega
  have a : t ≤ core k s t := le_add_of_nonneg_right (mul_nonneg (by omega) hs.le)
  rw [gap_eq]
  refine ⟨a,?_,by nlinarith [mul_pos l (show 0 < t by omega)]⟩
  have j : loss k s*t+bias k s < t^2 := by
    nlinarith [mul_lt_mul_of_pos_right ht (show 0 < t by omega),le_mul_of_one_le_right b.le p]
  have m : t^2 ≤ core k s t^2 := pow_le_pow_left₀ (by omega) a _
  nlinarith [mul_nonneg (show 0 ≤ core k s t-1 by omega) (show 0 ≤ 2*core k s t-1 by omega)]

theorem larger (hk : 8 ≤ |k|) (hs : 0 < s) (ht : loss k s+bias k s < t)
    (hL : m+1 < t) : m^3 < G k t s ∧ ¬∃ i : ℤ, i^3=G k t s := by
  obtain ⟨a,g,u⟩ := gap hk hs ht
  have r : StrictMono (fun i : ℤ => i^3) := (show Odd 3 from ⟨1,rfl⟩).strictMono_pow
  refine ⟨(r (show m < core k s t-1 by omega)).trans g,?_⟩
  rintro ⟨i,e⟩
  have l := r.lt_iff_lt.mp (show (core k s t-1)^3 < i^3 by rwa [e])
  have h := r.lt_iff_lt.mp (show i^3 < core k s t^3 by rwa [e])
  omega

#print axioms gap
#print axioms larger

end Sft

end ThreeCubesResearch.QC
