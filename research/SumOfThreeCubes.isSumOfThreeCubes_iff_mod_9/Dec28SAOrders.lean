import Dec28SAExtra

/-! Matching two prescribed valuations in a single balanced integral row. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer CRSplit

def ExactOrder (p : ℤ) (m : ℕ) (a : ℤ) := p^m ∣ a ∧ ¬p^(m+1) ∣ a

variable {n k C D r Y d a b p : ℤ} {U : Vec ℤ} {M V : Eis} {e m : ℕ}

theorem ExactOrder.of_residue (pp : Prime p) (h : p^m ≡ a [ZMOD p^(m+1)]) :
    ExactOrder p m a := by
  refine ⟨(h.of_dvd (pow_dvd_pow _ (by omega : m ≤ m+1))).dvd_iff.mp (dvd_refl _),?_⟩
  intro ha
  have hd := h.dvd_iff.mpr ha
  have hh : p^m*p ∣ p^m*1 := by rw [← pow_succ,mul_one]; exact hd
  exact pp.not_dvd_one ((mul_dvd_mul_iff_left (pow_ne_zero _ pp.ne_zero)).mp hh)

theorem ExactOrder.coefficient (ha : ExactOrder p m a) :
    ∃ t : ℤ, a=p^m*t ∧ ¬p∣t := by
  obtain ⟨t,ht⟩ := ha.1
  refine ⟨t,ht,?_⟩
  intro h
  apply ha.2
  rw [ht,pow_succ]
  exact mul_dvd_mul (dvd_refl _) h

theorem ExactOrder.mul (pp : Prime p) (ha : ExactOrder p e a) (hb : ExactOrder p m b) :
    ExactOrder p (e+m) (a*b) := by
  obtain ⟨x,hx,hp⟩ := ha.coefficient
  obtain ⟨y,hy,hq⟩ := hb.coefficient
  rw [show a*b=p^(e+m)*(x*y) by rw [hx,hy,pow_add]; ring]
  refine ⟨dvd_mul_right ..,?_⟩
  rw [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ pp.ne_zero)]
  exact fun h => (pp.dvd_or_dvd h).elim hp hq

namespace Params

variable (P : Params n k C D U)

include P in
theorem base_large (w : Row n C D r Y d M V U) : k < 8*Y := by
  have hk := seed_pos P.seed
  have h₁ : k ≤ k^3 := by
    simpa using pow_le_pow_right₀ (show 1 ≤ k by omega) (by decide : 1 ≤ 3)
  have ht : 0 < k^3+17*n := by linarith [P.seed.chart.big,neg_le_abs n,abs_nonneg n]
  have hd : k*D < 8*C := by
    apply lt_of_mul_lt_mul_left _ P.seed.chart.pos.le
    rw [mul_left_comm _ k,mul_left_comm _ 8,P.seed.chart.c,P.seed.chart.d]
    linarith only [mul_pos hk ht]
  obtain ⟨y,hy⟩ := w.recover P.seed.data.anonzero
  apply lt_of_mul_lt_mul_left _ P.seed.data.dpos.le
  linarith only [hd,hy,sq_nonneg y]

theorem orders (w : Row n C D r Y d M V U) (pp : Prime p)
    (hv : ExactOrder p e P.v) (cp : IsCoprime p r)
    (he : 0 < e) (hm : 0 < m) (hr : ExactOrder p m (d-ell (M*V))) :
    ExactOrder p e (Y^3-n) ∧ ExactOrder p e (M*V).norm ∧
      ExactOrder p (e+m) (Y^3-(M*V).re^3-(M*V).im^3-n) := by
  obtain ⟨t,ht,nt⟩ := hv.coefficient
  have dp := dvd_pow_self p he.ne'
  have hp : d ≡ ell (M*V) [ZMOD p] :=
    Int.ModEq.symm (Int.modEq_iff_dvd.mpr (dvd_trans (dvd_pow_self _ hm.ne') hr.1))
  have hs := P.exact_support dp ht (pp.coprime_iff_not_dvd.mpr nt) cp.pow_left w pp.not_dvd_one hp
  have hy : ExactOrder p e (Y^3-n) := ⟨hs.1,by rw [pow_succ']; exact hs.2⟩
  have hu := (P.shift_row w hv.1 cp.pow_left).2.1.of_mul_right_right
  have hv' : ExactOrder p e (M*V).norm := by
    rw [w.eq] at hy
    exact ⟨hu.dvd_of_dvd_mul_left hy.1,fun h => hy.2 (dvd_mul_of_dvd_right h _)⟩
  refine ⟨hy,hv',?_⟩
  rw [show Y^3-(M*V).re^3-(M*V).im^3-n = (M*V).norm*(d-ell (M*V)) by
    have h := w.eq
    rw [norm_formula] at h
    rw [norm_formula,ell]
    linear_combination h]
  exact ExactOrder.mul pp hv' hr

#print axioms ExactOrder.of_residue
#print axioms ExactOrder.mul
#print axioms base_large
#print axioms orders

end Params
end ThreeCubesResearch.CubicBalance.SkewAlgebra
