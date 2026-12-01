import Collisions
import Finite
import Intervals
import Scales

namespace A373687

/-- Somu and Tran, Conjecture 14 for s=5. The pentagonal indices are nonnegative. -/
theorem every_positive_is_practical_plus_two_pentagonal {n : ℕ} (hn : 0 < n) :
    ∃ p k l : ℕ, 0 < p ∧ Nat.IsPractical p ∧ n = p + pent k + pent l := by
  by_cases hf : n ≤ 248832
  · exact finite_representations hn hf
  obtain ⟨M,a,b,rfl,ha,hb,hlo,hhi⟩ := exists_scale (Nat.lt_of_not_ge hf)
  obtain ⟨p,k,l,hp,hpr,heq⟩ := penta_interval (by positivity) hlo hhi
    (fun _ ht hs => practical_family_of_bound ha hb ht hs) (pent_density a b ha hb)
  exact ⟨p,k,l,hp,hpr,heq.symm⟩

end A373687

#print axioms A373687.every_positive_is_practical_plus_two_pentagonal
