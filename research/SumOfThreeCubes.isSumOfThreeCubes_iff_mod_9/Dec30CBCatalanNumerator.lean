import Dec30CBCatalanApproximants

/-! Selection of the first useful order and an unconditional numerator bound. -/

noncomputable section
namespace ThreeCubesResearch.Bridge.Catalan

open NX.Toric
open scoped Classical

set_option maxHeartbeats 2500000

section Least

open Pad

structure Least (K M Q : ℝ) (j : ℕ) : Prop where
  low : K^(3*j)≤ Q^2*(price*M^6)^j
  high : Q^2*(price*M^6)^(j+1)≤K^(3*(j+1))

variable {K M Q : ℝ} {j : ℕ}

theorem choose_order (h : 0< M) (e : price*M^6<K^3) (v : 1≤Q) :
    ∃ j, Least K M Q j := by
  have P : 0<price := by linarith [price_one]
  have f : 1<K^3/(price*M^6) := (one_lt_div (by positivity)).mpr e
  obtain ⟨n,l⟩ := pow_unbounded_of_one_lt (Q^2) f
  have u : ∃ j : ℕ, Q^2≤(K^3/(price*M^6))^(j+1) :=
    ⟨n,l.le.trans (pow_le_pow_right₀ f.le (by omega))⟩
  refine ⟨Nat.find u,?_,?_⟩
  · generalize g : Nat.find u=j
    cases j with
    | zero => simpa using one_le_pow₀ v (n:=2)
    | succ j =>
      have w := not_le.mp (Nat.find_min u (show j<Nat.find u by omega))
      rw [pow_mul K 3,←div_le_iff₀ (by positivity),←div_pow]
      exact w.le
  rw [pow_mul K 3,←le_div_iff₀ (by positivity),←div_pow]
  exact Nat.find_spec u

theorem Least.at_least_two (s : Least K M Q j) (m : 1≤ M) (q : 1≤Q)
    (k : 0<K) (i : price*M^6<K^3) (t : K^3≤130*M^3*Q) : 2≤j := by
  have m0 := zero_lt_one.trans_le m
  have q0 := zero_lt_one.trans_le q
  have h : K^3<Q*(price*M^6) := by
    apply t.trans_lt
    have f : 130<price := by norm_num [price,base]
    have g : 130*M^3<price*M^6 := lt_of_lt_of_le
      (mul_lt_mul_of_pos_right f (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ m (by decide : 3≤6)) (by linarith))
    rw [mul_comm Q]
    exact mul_lt_mul_of_pos_right g q0
  have z : K^(3*(1+1))<Q^2*(price*M^6)^(1+1) := by
    simpa only [pow_mul K 3,mul_pow] using pow_lt_pow_left₀ h (by positivity) (by decide : 2≠0)
  have P : 0<price := by linarith [price_one]
  have l := s.high
  by_contra! v
  rcases (show j=0 ∨ j=1 by omega) with a|a <;> subst j
  · exact z.not_ge (budget_next P.le k i.le l)
  exact z.not_ge l

theorem near_one {u T : ℝ} (h : |u|≤2) (l : |1-u^3+T*u^6|≤ |T|) :
    |u-1|≤130*|T| := by
  have r : |T*u^6|≤64*|T| := by
    rw [abs_mul,abs_pow,mul_comm 64,show (64:ℝ)=2^6 by norm_num]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h _) (abs_nonneg _)
  have e := abs_sub (1-u^3+T*u^6) (T*u^6)
  rw [add_sub_cancel_right,abs_sub_comm,show u^3-1=(u-1)*(u^2+u+1) by ring,abs_mul] at e
  have f : 1/2≤ |u^2+u+1| := (le_trans
    (by nlinarith [sq_nonneg (u+1/2)] : 1/2≤u^2+u+1) (le_abs_self _))
  linarith only [l,r,e,mul_le_mul_of_nonneg_left f (abs_nonneg (u-1))]

theorem force {p q : ℤ} (i : 0<q) (j : p≠q) (z : 0<K)
    (u : |(p:ℝ)/q-1|≤130*(M/K)^3) : K^3≤130*M^3*(q:ℝ) := by
  have q0 : (0:ℝ)<q := by exact_mod_cast i
  have h : (1:ℝ)≤ |(p:ℝ)-q| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr j)
  rw [div_sub_one (by positivity : (q:ℝ)≠0),abs_div,abs_of_pos q0,div_pow] at u
  field_simp at u
  linarith only [u,mul_le_mul_of_nonneg_right h (by positivity : 0≤K^3)]

#print axioms choose_order
#print axioms Least.at_least_two
#print axioms force

end Least

section Order

open Pad

variable {m k n x y z g p q : ℤ} {j : ℕ}

theorem Chart.order_estimate (h : Chart n x y z k m p q g)
    (i : |p|≤2*q) (u : 4*m≤ |k|) (v : price*(m:ℝ)^6≤ |(k:ℝ)|^3)
    (s : Least |(k:ℝ)| m q j) :
    (|(k:ℝ)|^3)^j≤ (m:ℝ)^3*|(k:ℝ)|^3*8*|(n:ℝ)| *price^2*
      (price^3*(m:ℝ)^12)^j := by
  have m0 : (0:ℝ)< m := by exact_mod_cast h.mp
  have k0 : (k:ℝ)≠0 := by exact_mod_cast h.k0
  have q0 : (0:ℝ)<q := by exact_mod_cast h.qp
  have y0 : (y:ℝ)≠0 := by exact_mod_cast h.y0
  have z0 := abs_pos.mpr k0
  have d : |((m:ℝ)/k)^3|=((m:ℝ)/|(k:ℝ)|)^3 := by rw [abs_pow,abs_div,abs_of_pos m0]
  have t : |((m:ℝ)/k)^3|≤1/64 := by
    rw [d,show (1/64:ℝ)=(1/4)^3 by norm_num]
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ z0).mpr
      (by linarith only [show 4*(m:ℝ)≤ |(k:ℝ)| by exact_mod_cast u])) _
  obtain ⟨a,b,w,r⟩ := branch t
  have e : Quad m k a b := by
    refine ⟨h.k0,h.mp.ne',r.sum,?_⟩
    rw [mul_assoc,r.prod]
    field_simp
  have b1 : b≠1 := by
    intro j
    have l : a=0 := by linarith [r.sum]
    have f := e.prod
    rw [l,mul_zero,zero_mul] at f
    exact pow_ne_zero 3 m0.ne' f.symm
  have f : |(p:ℝ)/q|≤2 := by
    rw [abs_div,abs_of_pos q0,div_le_iff₀ q0]
    exact_mod_cast i
  have l := r.factor f
  rw [←h.real_form,abs_div,abs_pow,←mul_div_assoc,le_div_iff₀ (by positivity)] at l
  exact h.by_order (P:=P j) (Q:=Q j) (P':=P (j+1)) (Q':=Q (j+1)) (F:=w⁻¹)
    (B:=base) (D:=8) (R:=price) (j:=j) i e (le_of_eq (rfl : 2*base^2=price)) price_one v l
    (r.approx (M:=m) (K:=|(k:ℝ)|) d j) (r.approx (M:=m) (K:=|(k:ℝ)|) d (j+1)) (adjacent j b1) s.high s.low

theorem Chart.short (h : Chart n x y z k m p q g) (l : |z|≤ |y|) (f : |n|≤ |y|^3) :
    |p|≤2*q := by
  have a : |x|^3≤3*|y|^3 := by
    rw [←abs_pow,show x^3=n-y^3-z^3 by linear_combination h.level]
    have t := abs_sub (n-y^3) (z^3)
    have r := abs_sub n (y^3)
    rw [abs_pow] at r t
    linarith only [r,t,f,pow_le_pow_left₀ (abs_nonneg z) l 3]
  have b : |x|≤2*|y| := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (by positivity)
    nlinarith [show 0≤ |y|^3 by positivity]
  have g0 : g≠0 := left_ne_zero_of_mul (h.qy ▸ h.y0 : g*q≠0)
  rw [h.px,h.qy,abs_mul,abs_mul,abs_neg,abs_of_pos h.qp] at b
  exact le_of_mul_le_mul_left (by linarith only [b]) (abs_pos.mpr g0)

theorem Chart.near (h : Chart n x y z k m p q g) (l : |z|≤ |y|)
    (u : 4*m≤ |k|) (v : price*(m:ℝ)^6< |(k:ℝ)|^3)
    (d : p≠q) (t : |n| *|k|^3≤ m^3*|y|^3) :
    ∃ j : ℕ, 2≤j ∧ Least |(k:ℝ)| m q j ∧
      (|(k:ℝ)|^3)^j≤ (m:ℝ)^3*|(k:ℝ)|^3*8*|(n:ℝ)| *price^2*
        (price^3*(m:ℝ)^12)^j := by
  have M : (1:ℝ)≤ m := by exact_mod_cast (show (1:ℤ)≤ m by have := h.mp;omega)
  have Q : (1:ℝ)≤q := by exact_mod_cast (show (1:ℤ)≤q by have := h.qp;omega)
  have m0 := zero_lt_one.trans_le M
  have k0 : (k:ℝ)≠0 := by exact_mod_cast h.k0
  have y0 : (y:ℝ)≠0 := by exact_mod_cast h.y0
  have e : |n|≤ |y|^3 := by
    apply le_of_mul_le_mul_right _ (pow_pos (abs_pos.mpr h.k0) 3)
    apply t.trans
    rw [mul_comm (|y|^3)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.mp.le (by have := h.mp;omega) _)
      (by positivity)
  have i := h.short l e
  have b : |(p:ℝ)/q|≤2 := by
    rw [abs_div,abs_of_pos (zero_lt_one.trans_le Q),div_le_iff₀ (zero_lt_one.trans_le Q)]
    exact_mod_cast i
  have g := near_one (T:=((m:ℝ)/k)^3) b (by
    rw [←h.real_form,abs_div,abs_pow,abs_pow,abs_div,abs_of_pos m0,div_pow,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast t)
  rw [abs_pow,abs_div,abs_of_pos m0] at g
  obtain ⟨j,s⟩ := choose_order m0 v Q
  exact ⟨j,s.at_least_two M Q (abs_pos.mpr k0) v (force h.qp d (abs_pos.mpr k0) g),
    s,h.order_estimate i u v.le s⟩

#print axioms Chart.order_estimate
#print axioms Chart.near

end Order

section Limit

open Pad

variable {K M N Q : ℝ} {j : ℕ}

theorem threshold (k : 0<K) (m : 1≤ M)
    (h : 2*(price^3*M^12)≤K^3) :
    4*M≤K ∧ price*M^6<K^3 := by
  have u : 0< M := zero_lt_one.trans_le m
  have z : 64<price := by norm_num [price,base]
  have v : price*M^6≤price^3*M^12 := mul_le_mul
    (le_self_pow₀ price_one (by decide : 3≠0)) (pow_le_pow_right₀ m (by decide))
    (by positivity) (by positivity)
  have y : (4*M)^3<price*M^6 := by
    rw [mul_pow,show (4:ℝ)^3=64 by norm_num]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right z (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ m (by decide)) (by linarith))
  have s := pow_pos (show 0<4*M by positivity) 3
  exact ⟨le_of_pow_le_pow_left₀ (by decide : 3≠0) k.le (by linarith),by linarith⟩

theorem step_down (k : 0<K) (m : 0< M)
    (h : 2*(price^3*M^12)≤K^3) (j0 : 2≤j)
    (v : (K^3)^j≤ M^3*K^3*8*N*price^2*(price^3*M^12)^j) :
    K^3≤8*price^8*M^27*N ∧ (j:ℝ)< M^3*K^3*8*N*price^2 := by
  have r := zero_lt_one.trans_le price_one
  have z : 0<price^3*M^12 := by positivity
  have l : 2≤K^3/(price^3*M^12) := (le_div_iff₀ z).mpr h
  have b := (div_le_iff₀ (pow_pos z j)).mpr v
  rw [←div_pow] at b
  have x := (pow_le_pow_right₀ (one_le_two.trans l) j0).trans b
  rw [div_pow,div_le_iff₀ (by positivity)] at x
  constructor
  · apply le_of_mul_le_mul_left _ (pow_pos k 3)
    convert x using 1 <;> ring
  have e : (j:ℝ)<2^j := by exact_mod_cast Nat.lt_pow_self (by decide : 1<2)
  exact e.trans_le ((pow_le_pow_left₀ (by norm_num) l j).trans b)

variable {m k n x y z g p q : ℤ}

theorem Chart.cap (h : Chart n x y z k m p q g) (i : |z|≤ |y|)
    (d : p≠q) (t : |n| *|k|^3≤ m^3*|y|^3)
    (l : 2*(price^3*(m:ℝ)^12)≤ |(k:ℝ)|^3) :
    |(k:ℝ)|^3≤8*price^8*(m:ℝ)^27*|(n:ℝ)| ∧
    ∃ j : ℕ, (j:ℝ)< (m:ℝ)^3*|(k:ℝ)|^3*8*|(n:ℝ)| *price^2 ∧
      (q:ℝ)^2≤ |(k:ℝ)|^(3*(j+1)) := by
  have k0 : 0< |(k:ℝ)| := abs_pos.mpr (by exact_mod_cast h.k0)
  have M : (1:ℝ)≤ m := by exact_mod_cast (show 1≤ m by have := h.mp;omega)
  obtain ⟨a,b⟩ := threshold k0 M l
  obtain ⟨j,v,s,h⟩ := h.near i (by exact_mod_cast a) b d t
  obtain ⟨y,w⟩ := step_down k0 (zero_lt_one.trans_le M) l v h
  have u : 1≤ (price*(m:ℝ)^6)^(j+1) :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le price_one (one_le_pow₀ M))
  exact ⟨y,j,w,(le_mul_of_one_le_right (sq_nonneg _) u).trans s.high⟩

#print axioms step_down
#print axioms Chart.cap

end Limit

end ThreeCubesResearch.Bridge.Catalan
end
