import Dec27CRTaxCore

/-! Integer bounds for the Pell branch. A strictly positive
integer linear combination of the two Pell coordinates suffices.
After reduction of the cubic it is multiplied by a growing square. -/
namespace ThreeCubesResearch.CubicReturn.Taxicab.Seed

variable {q : Seed} {r s k n : ℤ}

theorem linear_bound (hp : 0<q.D) (sp : 0<s) (h : r^2-q.D*s^2=1) :
    r ≤ (q.D+1)*s := by
  by_contra! g
  have ds : 0 < (q.D+1)*s := by positivity
  have e := pow_le_pow_left₀ ds.le g.le 2
  have ss : 1 ≤ s^2 := by nlinarith
  nlinarith only [e,ss,h,mul_nonneg (sq_nonneg q.D) (sq_nonneg s),
    mul_pos hp (sq_pos_of_pos sp)]

theorem leading (dom : q.Dominates) (rp : 0<r) (sp : 0<s)
    (large : |q.a|<s) (h : r^2-q.D*s^2=1) :
    1≤q.a*r+q.b*s := by
  by_contra! bad
  have hb : q.a*r+q.b*s≤0 := by omega
  rcases dom with ⟨pa,da⟩|⟨pb,db⟩
  · have le : q.a*r≤ -(q.b*s) := by omega
    have e := pow_le_pow_left₀ (mul_pos pa rp).le le 2
    have f : q.a^2*r^2=q.a^2*q.D*s^2+q.a^2 := by
      linear_combination q.a^2*h
    nlinarith only [e,f,mul_le_mul_of_nonneg_right da (sq_nonneg s),sq_pos_of_pos pa]
  · have le : q.b*s≤ -(q.a*r) := by omega
    have e := pow_le_pow_left₀ (mul_pos pb sp).le le 2
    have f : q.a^2*r^2=q.a^2*q.D*s^2+q.a^2 := by
      linear_combination q.a^2*h
    have l : q.a^2<s^2 := by
      rw [←sq_abs q.a]
      simpa only [sq] using mul_self_lt_mul_self (abs_nonneg q.a) large
    have d : q.a^2*q.D+1≤q.b^2 := by omega
    nlinarith only [e,f,mul_le_mul_of_nonneg_right d (sq_nonneg s),l]

def cutoff (q : Seed) (n K : ℤ) :=
  max |q.a| (|q.c| *(q.D+1)+|q.d|+|q.B*n|+3*q.B^2*K)

theorem growth (g : q.OK) (rp : 0<r) (sp : 0<s) (h : r^2-q.D*s^2=1)
    (level : G (comb r s q.V q.U)+3*q.B*k=n)
    {K : ℤ} (big : q.cutoff n K<s) : K*s<k := by
  obtain ⟨l₁,l₂⟩ := max_lt_iff.mp big
  have lead := leading g.dom rp sp l₁ h
  have er : -q.c*r ≤ |q.c| *((q.D+1)*s) := mul_le_mul
    (neg_le_abs _) (linear_bound g.pos sp h) rp.le (abs_nonneg _)
  have es := mul_le_mul_of_nonneg_right (neg_le_abs q.d) sp.le
  have en : -(q.B*n) ≤ |q.B*n| *s := (neg_le_abs _).trans
    (le_mul_of_one_le_right (abs_nonneg _) (by omega))
  have eq : 3*q.B^2*k=(q.a*r+q.b*s)*s^2+q.c*r+q.d*s+q.B*n := by
    linear_combination q.B*level+reduction q h
  have ld := mul_le_mul_of_nonneg_right lead (sq_nonneg s)
  have top := mul_lt_mul_of_pos_right l₂ sp
  apply lt_of_mul_lt_mul_left _ (by positivity : 0≤3*q.B^2)
  linarith only [eq,er,es,en,ld,top]

#print axioms leading
#print axioms growth
end ThreeCubesResearch.CubicReturn.Taxicab.Seed
