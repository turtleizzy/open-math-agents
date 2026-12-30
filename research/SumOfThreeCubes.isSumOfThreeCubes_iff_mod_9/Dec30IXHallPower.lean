import Dec30IXHallGap

/-! The exponents 194/553 for the displacement and 48/553 for the pair sum. -/
namespace ThreeCubesResearch.IX.Hall

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1200

variable {n b w t x H j A : ℤ} {k : ℕ}

def cost (A : ℤ) : ℤ := 9^194 * A^38 * 6^437
def pairCost : ℤ := 1000000000^2 * 9^48

theorem Bounds.power (u : Bounds n b w t) (h : Row n b w t x H j)
    (pa : 0 < A) (lo : b^72 ≤ A*w)
    (hi : t ≤ 2*(3*3^k)*w^2) :
    j^553 ≤ cost A * (3^k)^437 * H^194 := by
  obtain ⟨hh,_,hj⟩ := u.height h
  obtain ⟨hp,hq⟩ := u.gap h
  have hb := u.small
  have hw := u.lower
  have ht := u.window
  have bp : 0 < b := by omega
  have wp : 0 < w := by omega
  have tp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have jp : 0 < j := by omega
  have Hp : 0 < H := by omega
  apply le_of_mul_le_mul_left _ (by positivity : 0 < w^1106)
  calc
    _ = (w^2*j)^553 := by ring
    _ ≤ (b^6*t^5)^553 := by gcongr
    _ = (b^3*t^12)^194 * (b^72)^38 * t^437 := by ring
    _ ≤ (9*w*H)^194 * (A*w)^38 * (2*(3*3^k)*w^2)^437 := by gcongr
    _ = _ := by unfold cost;ring

theorem Bounds.pair_power (u : Bounds n b w t) (h : Row n b w t x H j)
    (hi : w ≤ 1000000000*b^72) :
    |w^2|^553 ≤ pairCost * H^48 := by
  have hh := (u.height h).1
  have hb := u.small
  have hw := u.lower
  have ht := u.window
  have bp : 0 < b := by omega
  have wp : 0 < w := by omega
  have ht' : b^3*w^23 ≤ 9*H := by
    apply le_of_mul_le_mul_left _ wp
    calc
      _ = b^3*(w^2)^12 := by ring
      _ ≤ b^3*t^12 := by gcongr
      _ ≤ 9*w*H := hh
      _ = _ := by ring
  rw [abs_of_nonneg (sq_nonneg w)]
  calc
    _ = w^2*w^1104 := by ring
    _ ≤ (1000000000*b^72)^2*w^1104 := by gcongr
    _ = 1000000000^2 * (b^3*w^23)^48 := by ring
    _ ≤ 1000000000^2 * (9*H)^48 := by gcongr
    _ = _ := by unfold pairCost;ring

#print axioms Bounds.power
#print axioms Bounds.pair_power

end ThreeCubesResearch.IX.Hall
