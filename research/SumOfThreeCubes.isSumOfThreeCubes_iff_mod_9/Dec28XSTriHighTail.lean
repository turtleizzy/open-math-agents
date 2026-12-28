import Dec28XSTriHigh
import Dec28XSTriRate

/-! General order version of the shifted square-branch construction. -/
namespace ThreeCubesResearch.XS.Tri

def loss (k : ℕ) (K l : ℤ) := 2*2^k*(K+4+4*|l|) * ((k:ℤ)+2)

theorem Curve.high_tail (f : Curve) {k : ℕ} (t : Taylor k) {m : ℕ} {u : ℤ}
    (base : t.C=3^m*u) (unit : ¬3∣u) {s r : ℕ} {K n : ℤ} (hs : m<s)
    (qQ : (3:ℤ)^(k*s+m+1)∣f.Q^2) (qA : (3:ℤ)^(k*s+m+1)∣f.Q*3^s)
    (qR : f.Q^3=(3:ℤ)^(2*r)) (level : n=2*f.x^3+f.y^3+3*f.Q^3*f.v)
    (b : |f.x|≤K*f.Q^2) (d : |f.y|≤K*f.Q^2) (pk : 0≤K)
    (slack : loss k K f.l*f.Q^2*3^s<3^r*3^(k*s+m)) :
    Strong n (r+(k*s+m+1)) (r+1) := by
  obtain ⟨h,z,small,root,g⟩ := f.far_index t base unit hs qQ qA
  have p : 1≤((k:ℤ)+2)*3^s := one_le_mul_of_one_le_of_one_le
    (by omega) (one_le_pow₀ (by decide))
  obtain ⟨cx,cy⟩ := f.size (by omega) p b d pk (h:=h) (by omega)
  have main (a : ℤ) (e : |a|≤(K+4+4*|f.l|) * f.Q^2*(((k:ℤ)+2)*3^s)) :
      (2:ℤ)^k*(2*|a|)<3^r*3^(k*s+m) := by
    apply lt_of_le_of_lt _ slack
    unfold loss
    nlinarith only [mul_le_mul_of_nonneg_left e (by positivity : (0:ℤ)≤2*(2:ℤ)^k)]
  have a := main _ cx
  have v := main _ cy
  refine protected_tail (z:=f.Y h) root (r:=r) (l:=k*s+m+1) ?_ ?_ ?_
  · have ell : 2*|f.Y h|≤2^k*(2*|f.Y h|) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by decide))
    rw [pow_add]
    exact (ell.trans_lt v).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide) (Nat.le_succ _)) (by positivity))
  · apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℤ)≤2^k)
    exact a.trans_le (by
      rw [mul_left_comm ((2:ℤ)^k) (3^r)]
      exact mul_le_mul_of_nonneg_left g (by positivity))
  · rw [level,f.shift h,qR,pow_succ' _ (2*r)]

theorem high_pair_margin {n t x y : ℤ} {k m M c : ℕ} (w : Taylor (k+2)) {u : ℤ}
    (base : w.C=3^m*u) (unit : ¬3∣u)
    (g : PairPoint 2 t n (2*((k+1)*M)) x y)
    (large : c+m+1≤M) (slack : loss (k+2) (allowance 2 t) (2*t^2)<3^((k+1)*c)) :
    Strong n ((4*k+5)*M+((k+2)*c+m+1)) (3*((k+1)*M)+1) := by
  let j := (k+1)*M
  let s := M+c
  have pj : M≤j := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨f,q,l,eq,b,d⟩ := g.curve (by omega)
  have bound : (k+2)*s+m+1≤2*j+s := by
    unfold j s
    nlinarith [Nat.mul_le_mul_left (k+1) large]
  have q1 : (3:ℤ)^((k+2)*s+m+1)∣f.Q^2 := by
    rw [q,←pow_mul]
    apply pow_dvd_pow
    change _ ≤ 2*j*2
    unfold s at *
    omega
  have q2 : (3:ℤ)^((k+2)*s+m+1)∣f.Q*3^s := by
    rw [q,←pow_add]
    exact pow_dvd_pow _ bound
  rw [show (4*k+5)*M+((k+2)*c+m+1)=3*j+((k+2)*s+m+1) by unfold j s; ring]
  refine f.high_tail w base unit (by unfold s; omega) q1 q2 ?_ eq b d
    (by have := allowance_pos 2 t; omega) ?_
  · rw [q,←pow_mul]
    congr 1
    unfold j
    ring
  · rw [l,q,←pow_mul]
    have h := mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right slack (by positivity : (0:ℤ)<3^(2*((k+1)*M)*2)))
      (by positivity : (0:ℤ)<3^s)
    apply lt_of_lt_of_le h
    rw [←pow_add,←pow_add,←pow_add]
    apply pow_le_pow_right₀ (by decide)
    unfold j s
    nlinarith

theorem high_pair {n t x y : ℤ} {k m M c : ℕ} (w : Taylor (k+2)) {u : ℤ}
    (base : w.C=3^m*u) (unit : ¬3∣u)
    (g : PairPoint 2 t n (2*((k+1)*M)) x y)
    (large : c+m+1≤M) (slack : loss (k+2) (allowance 2 t) (2*t^2)<3^c) :
    Strong n ((4*k+5)*M+((k+2)*c+m+1)) (3*((k+1)*M)+1) := by
  exact high_pair_margin w base unit g large (slack.trans_le
    (pow_le_pow_right₀ (by decide) (Nat.le_mul_of_pos_left _ (by omega))))

#print axioms high_pair_margin
#print axioms Curve.high_tail
#print axioms high_pair
end ThreeCubesResearch.XS.Tri
