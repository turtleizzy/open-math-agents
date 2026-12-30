import Dec30QCRotorUnits
import Dec30QCRotorOffset

/-! Preserving a prescribed rotation when two exponents are enlarged. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


omit ρ in
theorem period_change {p b : ℕ} (h : b.Coprime p)
    (k u v : ℕ) : b^(k*(u + p.totient*v)) ≡ b^(k*u) [MOD p] := by
  rw [mul_add, pow_add, pow_mul _ k (p.totient*v), pow_mul _ p.totient v]
  have he := (Nat.ModEq.pow_totient (h.pow_left k)).pow v
  rw [one_pow] at he
  simpa using he.mul_left (b^(k*u))

omit ρ in
theorem reduce_power {p b : ℕ} (h : b.Coprime p)
    (k u : ℕ) : b^(k*(u%p.totient)) ≡ b^(k*u) [MOD p] := by
  have h' := period_change h k (u%p.totient) (u/p.totient)
  rw [Nat.mod_add_div] at h'
  exact h'.symm

theorem Base.coprime (P : Base) {i j : I} (h : i ≠ j) (m : ℕ) :
    (P.p i).Coprime (P.p j ^ m) :=
  ((Nat.coprime_primes (P.prime i) (P.prime j)).mpr (P.inj.ne h)).pow_right _

theorem Base.rotate_at (P : Base) {i j l : I} (hj : j ≠ i) (hl : l ≠ i)
    {t : T} (ht : addOrderOf t = P.p i ^ m) (k u v w : ℕ) :
    let f := (P.p i ^ m).totient
    P.p l ^ (k*(f*w)) • (P.p j ^ (k*(u%f + f*v)) • t) = P.p j ^ (k*u) • t := by
  intro f
  rw [← mul_smul]
  apply act_mod ht
  have he := period_change (P.coprime hl m) k 0 w
  simp only [zero_add,mul_zero,pow_zero] at he
  have hu := (period_change (P.coprime hj m) k (u%f) v).trans
    (reduce_power (P.coprime hj m) k u)
  simpa [f] using he.mul hu

theorem Base.compensate (P : Base) {i j l : I} (hi : j ≠ l)
    (hk : 0 < k) (he : 0 < ε) {f : ℕ} (hf : 0 < f) :
    ∃ D : ℕ, ∀ a ≥ D, ∀ u < f, ∃ v w : ℕ,
      |P.w (k • (ax i (-(a:ℤ)) + ax j (u+f*v : ℕ) + ax l (f*w : ℕ)))| < ε := by
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have fp : (0:ℝ) < f := by exact_mod_cast hf
  obtain ⟨A,hA⟩ := P.offset hi (div_pos (div_pos he kp) fp)
  obtain ⟨D,hD⟩ := exists_nat_gt ((f*A + f*P.r j) / P.r i)
  refine ⟨D,fun a ha u hu => ?_⟩
  have hu' : (u:ℝ)*P.r j ≤ (f:ℝ)*P.r j :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hu.le) (P.r_pos _).le
  have ha' := (div_lt_iff₀ (P.r_pos _)).mp
    (hD.trans_le (show (D:ℝ) ≤ a by exact_mod_cast ha))
  obtain ⟨v,w,e⟩ := hA ((a*P.r i-u*P.r j)/f) ((le_div_iff₀ fp).mpr (by linarith))
  refine ⟨v,w,?_⟩
  rw [abs_lt] at e
  rw [map_nsmul, nsmul_eq_mul]
  simp only [map_add, w_ax]
  push_cast
  change |(k:ℝ)*((-a:ℝ)*P.r i + (u+f*v:ℝ)*P.r j + (f*w:ℝ)*P.r l)| < ε
  rw [abs_mul, abs_of_pos kp, mul_comm, ← lt_div_iff₀ kp, abs_lt]
  obtain ⟨e1,e2⟩ := e
  constructor
  · field_simp at e1 ⊢
    linarith
  · field_simp at e2 ⊢
    linarith

#print axioms Base.rotate_at
#print axioms Base.compensate

end
end Rotor

end ThreeCubesResearch.QC
