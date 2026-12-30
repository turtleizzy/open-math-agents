import Dec30IXHallNorm

/-! A two-sided bound for the Hall norm. -/
namespace ThreeCubesResearch.IX.Hall

set_option maxHeartbeats 2000000

def tail (m s : ℤ) : ℤ :=
  4379114832*(m^0*s^11) + 10248313119*(m^1*s^10) + 11599639004*(m^2*s^9) + 5280716664*(m^3*s^8) -
    613627800*(m^4*s^7) - 690536684*(m^5*s^6) + 215222424*(m^6*s^5) - 28556544*(m^7*s^4) +
    2071760*(m^8*s^3) - 84816*(m^9*s^2) + 1824*(m^10*s^1) - 16*(m^11*s^0)

private theorem term_bound {m s : ℤ} (h : |m| ≤ s) (i j : ℕ) :
    -(s^(i+j)) ≤ m^i*s^j ∧ m^i*s^j ≤ s^(i+j) := by
  have hs := (abs_nonneg m).trans h
  apply abs_le.mp
  rw [abs_mul,abs_pow,abs_pow,abs_of_nonneg hs,pow_add]
  gcongr

theorem tail_bound {m s : ℤ} (h : |m| ≤ s) :
    |tail m s| ≤ 100000000000*s^11 := by
  have h0 := term_bound h 0 11
  have h1 := term_bound h 1 10
  have h2 := term_bound h 2 9
  have h3 := term_bound h 3 8
  have h4 := term_bound h 4 7
  have h5 := term_bound h 5 6
  have h6 := term_bound h 6 5
  have h7 := term_bound h 7 4
  have h8 := term_bound h 8 3
  have h9 := term_bound h 9 2
  have h10 := term_bound h 10 1
  have h11 := term_bound h 11 0
  norm_num only at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have hs : 0 ≤ s^11 := pow_nonneg ((abs_nonneg m).trans h) _
  unfold tail
  apply abs_le.mpr
  constructor <;> linarith

theorem norm_bound {m s : ℤ} (h : 1000*|m| ≤ s) :
    s^12 ≤ R m s ∧ R m s ≤ 1000000000*s^12 := by
  have h' : |m| ≤ s := by have := abs_nonneg m; omega
  have hs := (abs_nonneg m).trans h'
  have ht : 1000 * |m * tail m s| ≤ 100000000000*s^12 := by
    rw [abs_mul, ← mul_assoc]
    calc
      _ ≤ s * (100000000000*s^11) := by gcongr; exact tail_bound h'
      _ = _ := by ring
  have e : R m s = 752734096*s^12 + m * tail m s := by
    unfold R tail
    ring
  have hp : 0 ≤ s^12 := pow_nonneg hs _
  rw [e]
  have hm := le_abs_self (m * tail m s)
  have hn := neg_le_abs (m * tail m s)
  constructor <;> linarith

#print axioms norm_bound

end ThreeCubesResearch.IX.Hall
