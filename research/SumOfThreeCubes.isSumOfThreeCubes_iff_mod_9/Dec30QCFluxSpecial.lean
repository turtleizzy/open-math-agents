import Dec30QCFluxChosen

/-! The short row specializes accurately enough to force a polynomial monomial. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


open ICN.Thue (S O)
variable {u v w : S} {n N K : ℚ}

variable {z y c k p q t : ℚ} {T b : ℕ}

variable (s : Point l m n c k p q t N) (g : Huge N |k|) (h : Short N k c p q P Q d)
include s g h

omit s g in
theorem Short.special (l m : ℚ) :
    (E l m P Q).eval (c/k)=Q.eval (c/k)^3*cubic l m (c/k) (p/q) 1 := by
  unfold E cubic
  simp only [eval_add,eval_mul,eval_pow,eval_sub,eval_X,eval_ofNat,eval_C,h.hit]
  ring

theorem Point.small_value (f : Envelope l m a r N) :
    |k| ^(3*d)*|(C (r^3)*E l m P Q).eval (c/k)| ≤ N^34000000 := by
  have hk := g.pos
  have hn := f.pos
  have hq := abs_pos.mpr (s.qne g)
  have h₁ := (eval_mass zero_le_one (g.tiny (s.z_high g)) Q).trans h.bq
  have h₂ := mul_le_mul (mul_le_mul h.cost f.bound (abs_nonneg _) (by positivity))
    h₁ (abs_nonneg _) (by positivity)
  rw [eval_mul,eval_C,h.special,abs_mul,abs_mul,abs_pow,abs_pow,
    Nat.mul_comm 3 d,pow_mul]
  rw [show (|k| ^d)^3*(|r| ^3*(|Q.eval (c/k)| ^3*|cubic l m (c/k) (p/q) 1|)) =
      (|k| ^d*|r| * |Q.eval (c/k)|)^3*|cubic l m (c/k) (p/q) 1| by ring]
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) h₂ 3) (s.err g)
    (abs_nonneg _) (by positivity))
  rw [mul_assoc |q|,mul_assoc |q|,← pow_succ,← pow_add,mul_pow,
    mul_assoc,mul_left_comm (|q| ^3),mul_div_cancel₀ _ (by positivity : |q| ^3≠0),
    ← pow_mul,← pow_add]
  exact pow_le_pow_right₀ f.one (by decide)

omit s g h in
theorem support_one (hp : P.natDegree ≤ d) (hd : X^d ∣ P) :
    P=C (P.coeff d)*X^d := by
  ext i
  rw [coeff_C_mul_X_pow]
  rcases lt_trichotomy i d with h|rfl|h
  · rw [if_neg h.ne]
    exact X_pow_dvd_iff.mp hd i h
  · simp
  rw [if_neg h.ne']
  exact coeff_eq_zero_of_natDegree_lt (hp.trans_lt h)

theorem Point.mono (f : Envelope l m a r N) :
    ∃ y : ℚ, y≠0 ∧ E l m P Q=4*C y*X^(3*d) := by
  have h₀ := g.kill (s.z_high g) (s.z_low g) (f.cubic h.ip h.iq) (f.mass h.bp h.bq)
    (s.small_value g h f)
  have h₁ : X^(3*d) ∣ E l m P Q :=
    (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero 3 f.rne))).dvd_mul_left.mp h₀
  have e := support_one (degree_E h.dp h.dq) h₁
  have h₂ : (E l m P Q).coeff (3*d)≠0 := by
    intro he
    exact err_ne h.pz h.qn (l:=l) (m:=m) (by rw [e,he,map_zero,zero_mul])
  refine ⟨(E l m P Q).coeff (3*d)/4,div_ne_zero h₂ (by norm_num),?_⟩
  rw [← map_ofNat C 4,← map_mul,mul_div_cancel₀ _ (by norm_num : (4:ℚ)≠0)]
  exact e

#print axioms Short.special
#print axioms Point.small_value
#print axioms Point.mono


end
end Flux

end ThreeCubesResearch.QC
