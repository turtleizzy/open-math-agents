import Dec29ICNBox

/-! Stability of the sizes for as many steps as the main term dominates. -/
namespace ThreeCubesResearch.ICN
open Real
variable {I : Type*} [Fintype I] [DecidableEq I]
  {m : ℕ} {w : I → ZMod m} {k B a b u h d c : ℤ} {p q r : ℕ}
  {A L C : ℝ}

theorem exchange_stable (he : a*c=b^3+d) (hb : 1 < |b|) (hd : |d| < |b|) :
    c ≠ 0 ∧ |size a + size c - 3*size b| ≤ 1 := by
  have h : 2*|d| < |b|^3 := by
    have g : 0 < |b|^2-2 := by nlinarith [show 2 ≤ |b| by omega]
    nlinarith [mul_pos (show 0 < |b| by omega) g]
  have t := abs_sub (a*c) d
  rw [show a*c-d=b^3 by rw [he];ring,abs_pow] at t
  have := abs_nonneg d
  have j : a*c ≠ 0 := abs_pos.mp (by omega)
  have ha := left_ne_zero_of_mul j
  have hc := right_ne_zero_of_mul j
  have hn : b ≠ 0 := abs_pos.mp (by omega)
  have lo := size_product ha hc hn (by rw [mul_assoc,←abs_mul]; omega)
  have hi := exchange_log ha hc hn he (by omega)
  exact ⟨hc,abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩⟩

structure Band (A L C : ℝ) (q : ℕ) (a b : ℤ) : Prop where
  one : 1 ≤ A
  dim : (q:ℝ) ≤ 2*A
  nz : b ≠ 0
  slope : |size a - rho*size b| ≤ C*A-2
  size_b : |size b - L| ≤ C*A

omit [DecidableEq I] in
theorem Band.big (t : Band A L C q a b) (e : Bases I k B) (hB : size B ≤ C)
    (hC : 2 ≤ C) (hL : 4*C*A ≤ L) : B^q < |b| := by
  have g : B ≠ 0 := by linarith [e.pos]
  have h : 0 < C*A := mul_pos (by linarith) (by linarith [t.one])
  have hb : size (B^q) < size b := by
    rw [size_pow]
    have l := mul_le_mul t.dim hB (size_nonneg g) (by linarith [t.one])
    linarith [(abs_sub_le_iff.mp t.size_b).2]
  by_contra! hle
  have ql := size_mono t.nz (hle.trans (le_abs_self _))
  exact hb.not_ge ql

theorem Band.next (t : Band A L C q a b) (x : Box k B w p q r a b u h d)
    (e : Bases I k B) (he : wall h d a b u) (hB : size B ≤ C)
    (hC : 2 ≤ C) (hL : 4*C*A ≤ L) :
    Band (rho*A) (L/rho) C (q+r) b (b*u-h*a^2) := by
  have hb := t.big e hB hC hL
  have hd : |d| < |b| :=
    (x.dc.trans (pow_le_pow_left₀ (by linarith [e.one]) e.le q)).trans_lt hb
  obtain ⟨hn,hl⟩ := exchange_stable (forward he).1
    ((one_le_pow₀ e.pos).trans_lt hb) hd
  have hs := abs_sub_le_iff.mp t.slope
  have hb' := abs_sub_le_iff.mp t.size_b
  have ht := abs_sub_le_iff.mp hl
  have hp := rho_pos
  have hc : 0 < C*A := mul_pos (by linarith) (by linarith [t.one])
  have hr := rho_bounds
  refine ⟨one_le_mul_of_one_le_of_one_le (by linarith) t.one,?_,hn,?_,?_⟩
  · push_cast
    linarith [x.rq,mul_le_mul_of_nonneg_left t.dim hp.le]
  · have hb2 := congrArg (fun y => y*size b) rho_eq
    have hu := mul_le_mul_of_nonneg_left hs.1 hp.le
    have hv := mul_le_mul_of_nonneg_left hs.2 hp.le
    have hm := mul_le_mul_of_nonneg_left ht.1 hp.le
    have hk := mul_le_mul_of_nonneg_left ht.2 hp.le
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have hu := mul_le_mul_of_nonneg_left hb'.1 (sub_nonneg.mpr hr.2.le)
  have hv := mul_le_mul_of_nonneg_left hb'.2 (sub_nonneg.mpr hr.2.le)
  have ht' := mul_le_mul_of_nonneg_right hr.1 hc.le
  have eq : L/rho=(3-rho)*L := by
    rw [div_eq_iff hp.ne']
    linear_combination L*rho_eq
  rw [eq,abs_sub_le_iff]
  constructor <;> linarith

#print axioms Band.next
#print axioms Band.big
end ThreeCubesResearch.ICN
