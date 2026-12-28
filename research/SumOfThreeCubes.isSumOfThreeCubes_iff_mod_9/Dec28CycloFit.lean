import Dec28CycloQuadratic
import Dec28CycloBounds

/-! Explicit obstruction to a coherent choice of the two signs. -/
namespace ThreeCubesResearch.CycloGap

variable {P D p r W a b c z N K t C L₀ : ℤ}

def heightV (P D a b c : ℤ) :=
  weight (-D^2*a) (c*P*D-D^2*b) (c*P^2)

theorem v_bound (P D a b c : ℤ) (hp : p≠0) (hr : 1≤r) :
    V P D p r a b c^2 ≤ heightV P D a b c*p^2*r^4 := by
  have hr' : 0<r := by omega
  rw [mul_assoc (heightV _ _ _ _ _)]
  unfold V heightV
  rw [mul_assoc (-D^2*a),mul_assoc (c*P*D-D^2*b)]
  apply dot
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide : 2≤4)) (sq_nonneg p)
  · rw [mul_pow,←pow_mul]
  rw [←pow_mul]
  exact le_mul_of_one_le_left (by positivity) (one_sq hp)

theorem u_bounds (hd : D≠0) (hk : K≠0) (hr : 0<r) (h₀ : 0<L₀)
    (ht : p^2≤L₀*r*t^2) (ht' : r*t^2≤L₀*p^2)
    (gamma : (D^2*K)^2*L₀≤C) :
    p^4*r≤C*U D p r K t^2 ∧ U D p r K t^2≤C*p^4*r := by
  have h := one_sq (mul_ne_zero (pow_ne_zero 2 hd) hk)
  have hc : L₀≤C := (le_mul_of_one_le_left h₀.le h).trans gamma
  unfold U
  constructor
  · calc
      _ = p^2*(p^2*r) := by ring
      _ ≤ (L₀*r*t^2)*(p^2*r) := by gcongr
      _ ≤ C*(D^2*K)^2*r*t^2*(p^2*r) := by
        have hv : L₀≤C*(D^2*K)^2 := hc.trans (le_mul_of_one_le_right (by omega) h)
        gcongr
      _ = _ := by ring
  calc
    _ = (D^2*K)^2 * (r*t^2) * (p^2*r) := by ring
    _ ≤ (D^2*K)^2 * (L₀*p^2) * (p^2*r) := by gcongr
    _ = (D^2*K)^2 * L₀ * p^4*r := by ring
    _ ≤ _ := by gcongr

structure Limit (P D a b c N K L₀ C : ℤ) : Prop where
  base : 4 ≤ C
  quad : weight (P^2) (P*D) (D^2)≤C
  error : heightV P D a b c≤C
  lead : (D^2*K)^2*L₀≤C
  residue : (c^3*N^2)^2≤C^2

theorem impossible (l : Limit P D a b c N K L₀ C) (hd : D≠0) (hk : K≠0) (h₀ : 0<L₀)
    (hr : C^8<r) (hp : C^16*r^3<p^2)
    (ht : p^2≤L₀*r*t^2) (ht' : r*t^2≤L₀*p^2)
    (f : r*W=F P D p) (q : K*t=a+b*r+c*r*p+z*W) (d : p∣r^3-N) : False := by
  have h := l.base
  have hc : 0<C := by omega
  have hr' : 0<r := lt_trans (pow_pos hc _) hr
  have hp' : p≠0 := by rintro rfl;norm_num at hp;exact (not_lt_of_ge (by positivity)) hp
  obtain ⟨u,v⟩ := u_bounds hd hk hr' h₀ ht ht' l.lead
  refine paired (by omega) hr hp ?_ ?_ u v (relation f q) ?_ l.residue (residue d c z D)
  · exact (F_lower P p hd).trans (by gcongr)
  · exact (quadratic hp' (P^2) (P*D) (D^2)).trans
      (mul_le_mul_of_nonneg_right l.quad (by positivity))
  exact (v_bound P D a b c hp' hr').trans (by have := l.error;gcongr)

#print axioms impossible

end ThreeCubesResearch.CycloGap
