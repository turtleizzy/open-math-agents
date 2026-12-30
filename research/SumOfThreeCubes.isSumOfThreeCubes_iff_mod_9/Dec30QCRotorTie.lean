import Dec30QCRotorCenter

/-! Nearby scales with small reduced ratio share an exact integer numerator. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable {k m : ℕ} {ε : ℝ}


structure Ready (m M : ℕ) (w u : ℤ) (r : ℕ) : Prop where
  cop : m.Coprime r
  dvd : (m:ℤ) ∣ w-u
  rep : ∃ a : ℤ, u = r*a ∧ (2:ℤ)*M*|a| < (m:ℤ)

variable {M r s p q : ℕ} {w u v : ℤ}

theorem Small.ready (h : Small m (2*M) w r) (hc : m.Coprime r) :
    ∃ u : ℤ, Ready m M w u r := by
  obtain ⟨a,ha,hb⟩ := h
  exact ⟨r*a,hc,ha,a,rfl,by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hb⟩

theorem Ready.tie (h : Ready m M w u r) (g : Ready m M w v s)
    (hp : 0 < p) (lp : p ≤ M) (lq : q ≤ M) (e : r*q=s*p) : u=v := by
  obtain ⟨a,rfl,ha⟩ := h.rep
  obtain ⟨b,rfl,hb⟩ := g.rep
  have eq : (r:ℤ)*q=s*p := by exact_mod_cast e
  have d : (m:ℤ) ∣ (p:ℤ)*a-q*b := by
    apply h.cop.isCoprime.dvd_of_dvd_mul_left
    rw [show (r:ℤ)*(p*a-q*b) = p*((w-s*b)-(w-r*a)) by linear_combination -b*eq]
    exact dvd_mul_of_dvd_right (dvd_sub g.dvd h.dvd) _
  have small : |(p:ℤ)*a-q*b| < m := by
    apply (abs_sub _ _).trans_lt
    rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),
      abs_of_nonneg (Int.natCast_nonneg _)]
    have hp' : (p:ℤ) ≤ M := by exact_mod_cast lp
    have hq' : (q:ℤ) ≤ M := by exact_mod_cast lq
    linarith [mul_le_mul_of_nonneg_right hp' (abs_nonneg a),
      mul_le_mul_of_nonneg_right hq' (abs_nonneg b)]
  have ab : (p:ℤ)*a-q*b = 0 := by
    by_contra ne
    exact small.not_ge (Int.le_of_dvd (abs_pos.mpr ne) ((dvd_abs _ _).mpr d))
  apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by positivity)
  linear_combination r*ab + b*eq

#print axioms Ready.tie

end
end Rotor

end ThreeCubesResearch.QC
