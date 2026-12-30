import Dec30IXHallPower

/-! Displacement exponent 194/553 for nonzero multiples of three. -/
namespace ThreeCubesResearch.IX.Hall

set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1200

/-- The outputs use the sign of c, while H and j stay positive. -/
structure Witness (n C Z c x H j y z : ℤ) (k : ℕ) : Prop where
  sum : y+z = c
  diff : y-z = H
  cubic : x^3+y^3+z^3 = n + 3*c*j
  test : 3*c*(H^2-4*j) = 4*(n-x^3)-c^3
  parity : H^2-4*j ≡ c^2 [ZMOD 4]
  square : ∃ w : ℤ, |c| = w^2
  large : Z < |c| ∧ Z < j ∧ Z < H
  pos : 0 < j
  gap : 4*j < H
  precision : 3^k ∣ j
  bound : j^553 ≤ C * (3^k)^437 * H^194
  pair : |c|^553 ≤ pairCost * H^48

variable {n C Z c x H j y z : ℤ} {k : ℕ}

theorem Witness.neg (h : Witness n C Z c x H j y z k) :
    Witness (-n) C Z (-c) (-x) H j (-z) (-y) k := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,h.pos,h.gap,h.precision,h.bound,?_⟩
  · linear_combination -h.sum
  · linear_combination h.diff
  · linear_combination -h.cubic
  · linear_combination -h.test
  · rw [neg_sq];exact h.parity
  · rw [abs_neg];exact h.square
  · rw [abs_neg];exact h.large
  · rw [abs_neg];exact h.pair

theorem Witness.miss (h : Witness n C Z c x H j y z k) :
    (H-1)^2 < H^2-4*j ∧ H^2-4*j < H^2 := by
  have := h.pos
  have := h.gap
  constructor <;> nlinarith

theorem Witness.error (h : Witness n C Z c x H j y z k) :
    |x^3+y^3+z^3-n|^553 ≤ 3^553 * pairCost * C * (3^k)^437 * H^242 := by
  have hj := h.pos
  have h' := mul_le_mul h.pair h.bound (by positivity) (by unfold pairCost;positivity)
  rw [h.cubic,add_sub_cancel_left,abs_mul,abs_mul,abs_of_pos hj,
    abs_of_pos (by decide : (0:ℤ)<3),mul_pow,mul_pow]
  calc
    _ = 3^553 * (|c|^553*j^553) := by ring
    _ ≤ 3^553 * (pairCost*H^48*(C*(3^k)^437*H^194)) :=
      mul_le_mul_of_nonneg_left h' (by positivity)
    _ = _ := by ring

private theorem positive {A L : ℤ} (s : Seed n A L) (hn : 3 ∣ n)
    (hk : k = 0 ∨ n ≡ 6 [ZMOD 9]) (Z : ℤ) :
    ∃ c x H j y z : ℤ, Witness n (cost A) Z c x H j y z k := by
  obtain ⟨b,w,hb,d,hf⟩ := s.progression hn hk (20+A+|Z|+1000*|4*n|)
  have ha := s.Apos
  have hn' := abs_nonneg (4*n)
  have hz := le_abs_self Z
  have hz' := abs_nonneg Z
  obtain ⟨bw,lo,hi⟩ := d.scale ha (by omega) (by omega)
  have wp : 0 < w := by omega
  obtain ⟨t,tl,th,u⟩ := inputs s d wp hf
  obtain ⟨x,H,j,r,hj⟩ := u.realize
  have ut : w^2 ≤ t :=
    (le_mul_of_one_le_left (sq_nonneg w)
      (by
        have : (0:ℤ) < 3*3^k := by positivity
        omega)).trans tl
  have v : Bounds n b w t := ⟨by omega,by omega,bw,ut⟩
  obtain ⟨jp,g⟩ := v.gap r
  obtain ⟨p,y,z,hy,hd,he⟩ := r.present u.w1
  refine ⟨w^2,x,H,j,y,z,hy,hd,he,r.test,p,⟨w,abs_of_nonneg (sq_nonneg w)⟩,
    ?_,by omega,g,hj,v.power r ha lo th,v.pair_power r hi⟩
  rw [abs_of_nonneg (sq_nonneg w)]
  have := mono wp (by decide : 1 ≤ 2)
  omega

/-- The pair sum is a signed square. The displacement may be made arbitrarily
divisible by three when n is divisible by three but not by nine. -/
theorem rows (hne : n ≠ 0) (hn : 3 ∣ n) :
    ∃ C : ℤ, 0 < C ∧ ∀ k : ℕ, (k = 0 ∨ ¬9 ∣ n) → ∀ Z : ℤ,
      ∃ c x H j y z : ℤ, Witness n C Z c x H j y z k := by
  by_cases hn3 : n ≡ 3 [ZMOD 9]
  · obtain ⟨A,L,s⟩ := seeds (neg_ne_zero.mpr hne) (dvd_neg.mpr hn)
    have ha := s.Apos
    refine ⟨cost A,by unfold cost;positivity,?_⟩
    intro k _ Z
    obtain ⟨c,x,H,j,y,z,h⟩ := positive (k:=k) s (dvd_neg.mpr hn)
      (Or.inr (by unfold Int.ModEq at *;omega)) Z
    exact ⟨-c,-x,H,j,-z,-y,by simpa only [neg_neg] using h.neg⟩
  · obtain ⟨A,L,s⟩ := seeds hne hn
    have ha := s.Apos
    refine ⟨cost A,by unfold cost;positivity,?_⟩
    intro k hk
    apply positive s hn
    rcases hk with h|h
    · exact Or.inl h
    · exact Or.inr (by unfold Int.ModEq at *;omega)

#print axioms Witness.miss
#print axioms Witness.error
#print axioms rows

end ThreeCubesResearch.IX.Hall
