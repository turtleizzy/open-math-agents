import Dec27IDBasisOutput

/-! Extra integral multipliers for each rational complementary factor.
The two multipliers u,v also detect poles when b,c have a common prime. -/

namespace ThreeCubesResearch.ID.Basis.Table

def u (t : Table) (s : ℤ) := 2*s-t.a-2*t.c-t.b+t.P
def v (t : Table) (s : ℤ) := 2*s-t.d-2*t.b-t.c+t.Q

theorem extra {b c u v P Q : ℤ} {A : ℚ} (hc : c≠0) (h1 : b*u=P*Q)
    (h2 : c*v=P*Q) (h3 : c*A=(b:ℚ)*P) :
    (u:ℚ)*A=v*P ∧ (Q:ℚ)*A=b*v := by
  have h4 : (b:ℚ)*u=(P:ℚ)*Q := by exact_mod_cast h1
  have h5 : (c:ℚ)*v=(P:ℚ)*Q := by exact_mod_cast h2
  constructor <;> apply mul_left_cancel₀ (show (c:ℚ)≠0 by exact_mod_cast hc)
  · linear_combination (u:ℚ)*h3+(P:ℚ)*h4-(P:ℚ)*h5
  linear_combination (Q:ℚ)*h3-(b:ℚ)*h5

theorem mul_den {h d : ℤ} {A : ℚ} (he : (h:ℚ)*A=d) : (A.den:ℤ) ∣ h := by
  apply A.isCoprime_num_den.symm.dvd_of_dvd_mul_right
  refine ⟨d,?_⟩
  have hq : (h:ℚ)*A.num=(A.den:ℚ)*d := by
    rw [←Rat.den_mul_eq_num,←he]
    ring
  exact_mod_cast hq

variable {t : Table} {s k : ℤ} {A B : ℚ}

theorem extra_den (ht : t.Good s k) (hr : t.Regular) (hc : t.Chart A B) :
    ((A.den:ℤ) ∣ t.c ∧ (A.den:ℤ) ∣ t.Q ∧ (A.den:ℤ) ∣ t.u s) ∧
    ((B.den:ℤ) ∣ t.b ∧ (B.den:ℤ) ∣ t.P ∧ (B.den:ℤ) ∣ t.v s) := by
  have h1 : t.b*t.u s=t.P*t.Q := by
    have h := ht.1
    unfold X at h
    unfold u Q
    linear_combination h
  have h2 : t.c*t.v s=t.P*t.Q := by
    have h := ht.2.1
    unfold Y at h
    unfold v P
    linear_combination h
  obtain ⟨hu,hq⟩ := extra hr.2 h1 h2 hc.1
  rw [mul_comm t.P] at h1 h2
  obtain ⟨hv,hp⟩ := extra hr.1 h2 h1 hc.2
  exact ⟨⟨mul_den (d:=t.b*t.P) (by push_cast;exact hc.1),
    mul_den (d:=t.b*t.v s) (by push_cast;exact hq),
    mul_den (d:=t.v s*t.P) (by push_cast;exact hu)⟩,
    ⟨mul_den (d:=t.c*t.Q) (by push_cast;exact hc.2),
    mul_den (d:=t.c*t.u s) (by push_cast;exact hp),
    mul_den (d:=t.u s*t.Q) (by push_cast;exact hv)⟩⟩

#print axioms extra
#print axioms mul_den
#print axioms extra_den
end ThreeCubesResearch.ID.Basis.Table
