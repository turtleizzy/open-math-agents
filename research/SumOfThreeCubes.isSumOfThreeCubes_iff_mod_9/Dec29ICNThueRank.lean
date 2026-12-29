import Dec29ICNThueDegree

/-! An independent pair of divided derivatives after specialization. -/
namespace ThreeCubesResearch.ICN.Thue
open Polynomial
noncomputable section

def minor (P Q : ℕ → Poly) (i j : ℕ) : Poly := P i*Q j-Q i*P j

structure Jet (P Q : ℕ → Poly) : Prop where
  p (i : ℕ) : ((i:Poly)+1)*P (i+1) =
      D*derivative (P i)+(18+54*(i:Poly))*X*P i-4*Q i
  q (i : ℕ) : ((i:Poly)+1)*Q (i+1) =
      D*derivative (Q i)+(9+54*(i:Poly))*X*Q i-6*P i

variable {P Q : ℕ → Poly}

lemma Jet.initial (h : Jet P Q) : minor P Q 1 0 = W (P 0) (Q 0) := by
  unfold minor W
  have hp := h.p 0
  have hq := h.q 0
  simp only [Nat.cast_zero,zero_add,one_mul] at hp hq
  rw [hp,hq]
  ring

lemma Jet.der_minor (h : Jet P Q) (i j : ℕ) :
    D*derivative (minor P Q i j) =
      ((i:Poly)+1)*minor P Q (i+1) j + ((j:Poly)+1)*minor P Q i (j+1) -
      (27+54*((i:Poly)+(j:Poly)))*X*minor P Q i j := by
  unfold minor
  rw [derivative_sub,derivative_mul,derivative_mul]
  linear_combination -(Q j)*(h.p i) + (P j)*(h.q i) + (Q i)*(h.p j) - (P i)*(h.q j)

lemma Jet.minor_orders {J : ℕ} {s : ℚ} (h : Jet P Q) (hs : D.eval s ≠ 0)
    (hzero : ∀ i ≤ J, ∀ j ≤ J, (minor P Q i j).eval s = 0) :
    ∀ k i j : ℕ, i+k ≤ J → j+k ≤ J → (X-C s)^(k+1) ∣ minor P Q i j := by
  intro k
  induction k with
  | zero =>
    intro i j hi hj
    rw [pow_one]
    exact dvd_iff_isRoot.mpr (hzero i hi j hj)
  | succ k ih =>
    intro i j hi hj
    have hm := ih i j (by omega) (by omega)
    apply raise hs hm
    rw [h.der_minor]
    exact dvd_sub (dvd_add
      (dvd_mul_of_dvd_right (ih (i+1) j (by omega) (by omega)) _)
      (dvd_mul_of_dvd_right (ih i (j+1) (by omega) (by omega)) _))
      (dvd_mul_of_dvd_right hm _)

theorem Jet.rank {k l J : ℕ} {s : ℚ} (h : Jet P Q)
    (hp : (P 0).natDegree ≤ k) (hq : (Q 0).natDegree ≤ k)
    (hn : (Q 0).eval 0 ≠ 0) (he : X^(l+1) ∣ Err (P 0) (Q 0))
    (hj : 2*k+1 < l+J) (hz : s ≠ 0) (hs : D.eval s ≠ 0) :
    ∃ i ≤ J, ∃ j ≤ J, (minor P Q i j).eval s ≠ 0 := by
  by_contra! hzero
  have hx : X ∣ Err (P 0) (Q 0) := dvd_trans (dvd_pow_self X (by omega : l+1≠0)) he
  have ht := (order_bound hp hq hn he).1
  have hw := h.minor_orders hs hzero (J-1) 1 0 (by omega) (by omega)
  rw [h.initial,Nat.sub_add_cancel (by omega : 1 ≤ J)] at hw
  have cp : IsCoprime X (X-C s) := x_coprime_of_eval (by simp [hz])
  have big := cp.pow_left.pow_right.mul_dvd (W_dvd hn he) hw
  have bad := natDegree_le_of_dvd big (W_ne hn hx)
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (X_sub_C_ne_zero _)),
    natDegree_X_pow,natDegree_pow,natDegree_X_sub_C] at bad
  have := degree_W hp hq
  omega

theorem Jet.nonvanishing {k l J : ℕ} {s : ℚ} (h : Jet P Q)
    (hp : (P 0).natDegree ≤ k) (hq : (Q 0).natDegree ≤ k)
    (hn : (Q 0).eval 0 ≠ 0) (he : X^(l+1) ∣ Err (P 0) (Q 0))
    (hj : 2*k+1 < l+J) (hz : s ≠ 0) (hs : D.eval s ≠ 0)
    (r : ℚ) :
    ∃ i ≤ J, (P i).eval s ≠ r*(Q i).eval s := by
  obtain ⟨i,hi,j,hj',hij⟩ := h.rank hp hq hn he hj hz hs
  by_contra! hzero
  apply hij
  simp only [minor,eval_sub,eval_mul,hzero i hi,hzero j hj']
  ring

#print axioms Jet.der_minor
#print axioms Jet.rank
#print axioms Jet.nonvanishing
end
end ThreeCubesResearch.ICN.Thue
