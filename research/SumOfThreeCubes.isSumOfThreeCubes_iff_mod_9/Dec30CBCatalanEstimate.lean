import Dec30CBCatalanCoordinates

/-! Power arithmetic and the numerator inequality for successive orders. -/

noncomputable section
namespace ThreeCubesResearch.Bridge.Catalan

open NX.Toric
open scoped Classical

set_option maxHeartbeats 2500000

section Power

variable {K M Q C R D H X B : ℝ} {j : ℕ}

theorem cost (g : 2*C^2≤R) (j : ℕ) :
    2*(C^(j+1))^2 ≤ R^(j+1) := by
  calc
    _ = 2*(C^2)^(j+1) := by rw [←pow_mul,←pow_mul,mul_comm 2 (j+1)]
    _ ≤ 2^(j+1)*(C^2)^(j+1) := mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by norm_num) (by omega : j+1≠0)) (by positivity)
    _ = (2*C^2)^(j+1) := by rw [mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) g _

theorem budget (k : 0<K) (m : 1≤ M) (g : 2*C^2≤R)
    (w : Q^2*(R*M^6)^(j+1)≤K^(3*(j+1))) :
    2*K^(3*j)*Q^2*C^(j+1)*(C^(j+1)*(M/K)^(3*(2*j+1)))≤1 := by
  have m0 : 0≤ M := by linarith
  have r0 : 0≤R := le_trans (by positivity) g
  rw [div_pow,←mul_div_assoc,←mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  calc
    _ = K^(3*j)*(Q^2*(2*(C^(j+1))^2*M^(3*(2*j+1)))) := by ring
    _ ≤ K^(3*j)*(Q^2*(R^(j+1)*M^(6*(j+1)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul (cost g j) (pow_le_pow_right₀ m (by omega : 3*(2*j+1)≤6*(j+1)))
          (by positivity) (by positivity)) (by positivity)) (by positivity)
    _ = K^(3*j)*(Q^2*(R*M^6)^(j+1)) := by rw [mul_pow,pow_mul M 6]
    _ ≤ K^(3*j)*K^(3*(j+1)) := mul_le_mul_of_nonneg_left w (by positivity)
    _ = _ := by rw [←pow_add,show 3*j+3*(j+1)=3*(2*j+1) by omega]

theorem budget_next (i : 0≤R) (k : 0<K) (v : R*M^6≤K^3)
    (w : Q^2*(R*M^6)^(j+1)≤K^(3*(j+1))) :
    Q^2*(R*M^6)^(j+1+1)≤K^(3*(j+1+1)) := by
  rw [pow_succ (R*M^6) (j+1),pow_mul K 3,pow_succ (K^3) (j+1),←mul_assoc]
  rw [pow_mul K 3] at w
  exact mul_le_mul w v (by positivity) (by positivity)

theorem combine (k : 1≤K) (m : 1≤ M) (r : 1≤R) (q : 0<Q) (h : 0<H)
    (e : D*H^3≤B*X)
    (g : Q^2≤ M*H) (l : K^(3*j)≤Q^2*(R*M^6)^j)
    (u : 1≤ K^(3*(j+1))*Q^2*R^(j+2)*D) :
    (K^3)^j ≤ M^3*K^3*B*X*R^2*(R^3*M^12)^j := by
  have k0 : 0<K := by linarith
  have m0 : 0< M := by linarith
  have r0 : 0<R := by linarith
  have z : Q^4 ≤ M^3*(K^(3*(j+1))*R^(j+2)*(B*X)) := by
    apply le_of_mul_le_mul_left _ (show 0<Q^2 by positivity)
    calc
      _ = (Q^2)^3 := by ring
      _ ≤ (M*H)^3 := pow_le_pow_left₀ (by positivity) g _
      _ = M^3*(1*H^3) := by ring
      _ ≤ M^3*(K^(3*(j+1))*Q^2*R^(j+2)*D*H^3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u (by positivity))
          (by positivity)
      _ = M^3*(K^(3*(j+1))*Q^2*R^(j+2)*(D*H^3)) := by ring
      _ ≤ M^3*(K^(3*(j+1))*Q^2*R^(j+2)*(B*X)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (by positivity)) (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (show 0<K^(3*j) by positivity)
  calc
    _ = (K^(3*j))^2 := by rw [←pow_mul  K 3 j,sq]
    _ ≤ (Q^2*(R*M^6)^j)^2 := pow_le_pow_left₀ (by positivity) l 2
    _ = Q^4*((R*M^6)^j)^2 := by ring
    _ ≤ (M^3*(K^(3*(j+1))*R^(j+2)*(B*X)))*((R*M^6)^j)^2 :=
      mul_le_mul_of_nonneg_right z (by positivity)
    _ = _ := by ring

#print axioms budget
#print axioms combine

end Power

section Bound

open Polynomial

structure Approx (K M a b F C : ℝ) (P Q : ℤ[X]) (j : ℕ) : Prop where
  dp : P.natDegree≤j
  dq : Q.natDegree≤j
  outside : |aeval a P| +2*|aeval a Q|≤ C^(j+1)
  inside : |aeval b Q|≤ C^(j+1)
  error : |aeval b P-aeval b Q*F|≤ C^(j+1)*(M/K)^(3*(2*j+1))

variable {m k n x y z g p q : ℤ} {a b F B D R : ℝ}
  {P Q P' Q' : ℤ[X]} {j : ℕ}

theorem estimate (s : Quad m k a b) (h : 0<q) (i : |p|≤2*q) (v : 0< m)
    (c : 2*B^2≤R)
    (l : Approx |(k:ℝ)| m a b F B P Q j) (w : aeval b (err p q P Q)≠0)
    (t : (q:ℝ)^2*(R*(m:ℝ)^6)^(j+1)≤ |(k:ℝ)|^(3*(j+1))) :
    1≤ |(k:ℝ)|^(3*j)*(q:ℝ)^2*R^(j+1)*|(p:ℝ)/q-F| := by
  have h0 : (k:ℝ)≠0 := by exact_mod_cast s.kn
  have v0 : (1:ℝ)≤ m := by exact_mod_cast (show 1≤ m by omega)
  have u := s.gap h i l.dp l.dq w l.outside l.inside l.error
    (budget (abs_pos.mpr h0) v0 c t)
  apply u.trans
  rw [show 2*|(k:ℝ)|^(3*j)*(q:ℝ)^2*(B^(j+1))^2=
    |(k:ℝ)|^(3*j)*(q:ℝ)^2*(2*(B^(j+1))^2) by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (cost c j) (by positivity)) (abs_nonneg _)

theorem Chart.by_order (h : Chart n x y z k m p q g) (i : |p|≤2*q)
    (s : Quad m k a b) (c : 2*B^2≤R) (r : 1≤R) (v : R*(m:ℝ)^6≤ |(k:ℝ)|^3)
    (e : |(p:ℝ)/q-F| *|(y:ℝ)|^3≤D*|(n:ℝ)|)
    (l : Approx |(k:ℝ)| m a b F B P Q j)
    (u : Approx |(k:ℝ)| m a b F B P' Q' (j+1))
    (w : aeval b P*aeval b Q'≠aeval b P'*aeval b Q)
    (t : (q:ℝ)^2*(R*(m:ℝ)^6)^(j+1)≤ |(k:ℝ)|^(3*(j+1)))
    (f : |(k:ℝ)|^(3*j)≤(q:ℝ)^2*(R*(m:ℝ)^6)^j) :
    (|(k:ℝ)|^3)^j≤ (m:ℝ)^3*|(k:ℝ)|^3*D*|(n:ℝ)| *R^2*(R^3*(m:ℝ)^12)^j := by
  have K : (1:ℝ)≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs s.kn
  have M : (1:ℝ)≤ m := by exact_mod_cast (show (1:ℤ)≤ m by have := h.mp;omega)
  have H : 0< |(y:ℝ)| := abs_pos.mpr (by exact_mod_cast h.y0)
  have q0 : (0:ℝ)< q := by exact_mod_cast h.qp
  have r0 : 0≤R := le_trans zero_le_one r
  have k0 : 0< |(k:ℝ)| := lt_of_lt_of_le zero_lt_one K
  apply combine K M r q0 H e (by exact_mod_cast h.denominator) f
  rcases err_one p q h.qp w with d|d
  · apply (estimate s h.qp i h.mp c l d t).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ K (by omega : 3*j≤3*(j+1)))
        (by positivity)) (pow_le_pow_right₀ r (by omega : j+1≤j+2))
      (by positivity) (by positivity)) (abs_nonneg _)
  exact estimate s h.qp i h.mp c u d (budget_next r0 k0 v t)

#print axioms estimate
#print axioms Chart.by_order

end Bound

end ThreeCubesResearch.Bridge.Catalan
end
