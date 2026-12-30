import Dec30VTSupply

/-! Both linear labels have multiplicative price bounded by a fourth root of row height. -/
namespace ThreeCubesResearch.VT.Chart

open WT

set_option maxHeartbeats 1800000

variable {n U V : ℤ} (p : Chart n)

def price (U V : ℤ) : ℕ := max (p.P U V).natAbs (p.b.natAbs*V.natAbs)
def size (U V : ℤ) : ℕ := max (max (p.A U V).natAbs (p.B U V).natAbs) (p.C U V).natAbs
def factor : ℕ := 8*n.natAbs^3 + 4*p.a.natAbs^2*p.b.natAbs +
  (8*n.natAbs^3*p.b.natAbs^2 + 4*p.b.natAbs^3)

private theorem fourth {x y z : ℕ} (h : x≤y+z) :
    x^4 ≤ 8*y^3*x + 4*z^2*x^2 := by
  by_cases a : x≤2*y
  · have i := Nat.mul_le_mul_right x (Nat.pow_le_pow_left a 3)
    rw [mul_pow,←pow_succ] at i
    exact i.trans (Nat.le_add_right _ _)
  have a : x≤2*z := by omega
  have i := Nat.mul_le_mul_right (x^2) (Nat.pow_le_pow_left a 2)
  rw [mul_pow,←pow_add] at i
  exact i.trans (Nat.le_add_left _ _)

theorem C_lower (U V : ℤ) : p.b.natAbs * (p.P U V).natAbs^2 * V.natAbs^2 ≤
    (p.C U V).natAbs := by
  have g := p.large
  rw [←Int.natCast_natAbs] at g
  have j : 0<p.k.natAbs := by omega
  have h : 1≤p.k.natAbs^3 := Nat.succ_le_of_lt (pow_pos j 3)
  rw [C,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,
    Int.natAbs_pow,Int.natAbs_pow]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (by simpa using Nat.mul_le_mul_right p.b.natAbs h))

theorem P_fourth (U V : ℤ) : (p.P U V).natAbs^4 ≤
    (8*n.natAbs^3 + 4*p.a.natAbs^2*p.b.natAbs)*p.size U V := by
  have h : (p.P U V).natAbs≤(n*U).natAbs+(p.a*p.b*V).natAbs := by
    unfold P
    simpa only [sub_eq_add_neg,Int.natAbs_neg] using Int.natAbs_add_le (n*U) (-(p.a*p.b*V))
  refine (fourth h).trans ?_
  rw [add_mul]
  apply Nat.add_le_add
  · have i : (p.A U V).natAbs≤p.size U V := by unfold size;omega
    refine le_trans ?_ (Nat.mul_le_mul_left _ i)
    rw [A,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow]
    exact le_of_eq (by ring)
  have i : (p.C U V).natAbs≤p.size U V := le_max_right _ _
  refine le_trans ?_ (Nat.mul_le_mul_left _ ((p.C_lower U V).trans i))
  rw [Int.natAbs_mul,Int.natAbs_mul]
  exact le_of_eq (by ring)

theorem V_fourth (ha : p.a≠0) (U V : ℤ) : (p.b.natAbs*V.natAbs)^4 ≤
    (8*n.natAbs^3*p.b.natAbs^2 + 4*p.b.natAbs^3)*p.size U V := by
  have h : V.natAbs≤(n*p.W U V).natAbs+(p.P U V).natAbs := by
    have i := Int.natAbs_add_le (n*p.W U V) (-(p.P U V))
    rw [←sub_eq_add_neg,p.linear,Int.natAbs_neg,Int.natAbs_mul] at i
    exact (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr (pow_ne_zero 2 ha))).trans i
  rw [mul_pow]
  refine (Nat.mul_le_mul_left _ (fourth h)).trans ?_
  rw [mul_add,add_mul]
  apply Nat.add_le_add
  · have i : (p.B U V).natAbs≤p.size U V := by unfold size;omega
    refine le_trans ?_ (Nat.mul_le_mul_left _ i)
    rw [B,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_pow]
    exact le_of_eq (by ring)
  have i : (p.C U V).natAbs≤p.size U V := le_max_right _ _
  refine le_trans ?_ (Nat.mul_le_mul_left _ ((p.C_lower U V).trans i))
  exact le_of_eq (by ring)

theorem price_fourth (ha : p.a≠0) (U V : ℤ) :
    (p.price U V)^4 ≤ p.factor*p.size U V := by
  rw [price,factor,add_mul]
  rcases le_total (p.P U V).natAbs (p.b.natAbs*V.natAbs) with i|i
  · rw [max_eq_right i]
    exact (p.V_fourth ha U V).trans (Nat.le_add_left _ _)
  rw [max_eq_left i]
  exact (p.P_fourth U V).trans (Nat.le_add_right _ _)

#print axioms price_fourth

end ThreeCubesResearch.VT.Chart
