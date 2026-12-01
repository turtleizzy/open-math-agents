import FourRepresentations

namespace A336431

/-- The scales used by the annular cover of one dyadic band. -/
def annularBases : List ℕ :=
  [80,96,100,120,150,160,192,200,240,300,320,400,480,600,800,960,1200,1600,2400,4800]

inductive AnnularTree where
  | xsplit (t : ℤ) (l r : AnnularTree)
  | ysplit (t : ℤ) (l r : AnnularTree)
  | root (m : ℕ) (shift : ℤ)

def AnnularTree.check : AnnularTree → ℤ → ℤ → ℤ → ℤ → Bool
  | .xsplit t l r, a,b,c,d => l.check a t c d && r.check t b c d
  | .ysplit t l r, a,b,c,d => l.check a b c t && r.check a b t d
  | .root m z, a,b,c,d =>
    let A := a + 2*(m:ℤ)*z
    let B := b + 2*(m:ℤ)*z
    let lo := max 0 (max A (-B))
    let hi := max (-A) B
    decide (m ∈ annularBases ∧ 5*hi^2+3*hi < 2*c ∧
      2*d ≤ 5*lo^2-3*hi+2*m*(sigma m:ℤ))

lemma twice_heptagonal (k : ℤ) : 2*H k = k*(5*k-3) := by
  rcases Int.even_or_odd k with ⟨j,rfl⟩|⟨j,rfl⟩ <;> unfold H <;> ring_nf <;> omega

lemma AnnularTree.sound (tree : AnnularTree) (a b c d : ℤ) (valid : tree.check a b c d = true)
    {u n D : ℤ} (hD : 1 ≤ D) (hu0 : a*D ≤ u) (hu1 : u ≤ b*D)
    (hn0 : c*D^2 ≤ n) (hn1 : n ≤ d*D^2) :
    ∃ m ∈ annularBases, ∃ z : ℤ, H (u+2*m*D*z) < n ∧
      n-H (u+2*m*D*z) ≤ m*(sigma m:ℤ)*D^2 := by
  induction tree generalizing a b c d with
  | xsplit t l r ihl ihr =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp valid
    by_cases h : u ≤ t*D
    · exact ihl _ _ _ _ hl hu0 h hn0 hn1
    · exact ihr _ _ _ _ hr (by omega) hu1 hn0 hn1
  | ysplit t l r ihl ihr =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp valid
    by_cases h : n ≤ t*D^2
    · exact ihl _ _ _ _ hl hu0 hu1 hn0 h
    · exact ihr _ _ _ _ hr hu0 hu1 (by omega) hn1
  | root m z =>
    let A := a+2*(m:ℤ)*z
    let B := b+2*(m:ℤ)*z
    let l := max 0 (max A (-B))
    let h := max (-A) B
    let k := u+2*(m:ℤ)*D*z
    obtain ⟨hm,hlo,hhi⟩ := of_decide_eq_true valid
    change 5*h^2+3*h < 2*c at hlo
    change 2*d ≤ 5*l^2-3*h+2*m*(sigma m:ℤ) at hhi
    have Dpos : 0 < D := by omega
    have hAB : A*D ≤ k ∧ k ≤ B*D := by
      dsimp [A,B,k]; constructor <;> nlinarith only [hu0,hu1]
    have absHi : |k| ≤ h*D := by
      rw [abs_le]
      have ha := mul_le_mul_of_nonneg_right (le_max_left (-A) B) Dpos.le
      have hb := mul_le_mul_of_nonneg_right (le_max_right (-A) B) Dpos.le
      dsimp [h]; constructor <;> nlinarith only [ha,hb,hAB.1,hAB.2]
    have absLo : l*D ≤ |k| := by
      dsimp [l]; rw [max_mul_of_nonneg _ _ Dpos.le, max_mul_of_nonneg _ _ Dpos.le]
      simp only [zero_mul,max_le_iff,abs_nonneg,true_and]
      exact ⟨hAB.1.trans (le_abs_self k), by nlinarith only [neg_le_abs k,hAB.2]⟩
    have hl0 : 0 ≤ l := le_max_left _ _
    have hh0 : 0 ≤ h := by
      by_contra! hh
      have := mul_neg_of_neg_of_pos hh Dpos
      linarith [abs_nonneg k]
    have hsqL := mul_self_le_mul_self (mul_nonneg hl0 Dpos.le) absLo
    have hsqH := mul_self_le_mul_self (abs_nonneg k) absHi
    have hD2 : D ≤ D^2 := by nlinarith only [mul_nonneg (show 0 ≤ D-1 by omega) Dpos.le]
    have hwidth : |k| ≤ h*D^2 := absHi.trans (mul_le_mul_of_nonneg_left hD2 hh0)
    have hsq : |k| * |k| = k^2 := by rw [← abs_mul, abs_of_nonneg (mul_self_nonneg k),pow_two]
    rw [hsq] at hsqL hsqH
    refine ⟨m,hm,z,?_,?_⟩
    · have hscale := mul_lt_mul_of_pos_right hlo (sq_pos_of_pos Dpos)
      nlinarith only [twice_heptagonal k, hscale, hsqH, hn0, hwidth, neg_le_abs k]
    · have hscale := mul_le_mul_of_nonneg_right hhi (sq_nonneg D)
      nlinarith only [twice_heptagonal k, hscale, hsqL, hn1, hwidth, le_abs_self k]

end A336431
