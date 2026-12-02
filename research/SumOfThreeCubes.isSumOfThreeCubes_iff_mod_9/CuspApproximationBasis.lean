import Mathlib

/-! Unimodular parameter boxes at the real zero of an irreducible cubic.
The second basis vector can be found from any reduced Dirichlet approximant.
One of two translated squares stays away from the line on a controlled scale. -/
namespace ThreeCubesResearch.CuspApproximationBasis

theorem companion {a q : ℤ} (hq : 0<q) (cop : IsCoprime a q) :
    ∃ r s : ℤ, 0 ≤ s ∧ s < q ∧ a*s-q*r=1 := by
  obtain ⟨m,n,h⟩ := cop
  refine ⟨-n-m/q*a,m%q,Int.emod_nonneg _ hq.ne',Int.emod_lt_of_pos _ hq,?_⟩
  calc
    a*(m%q)-q*(-n-m/q*a) = a*(m%q+q*(m/q))+q*n := by ring
    _ = 1 := by rw [Int.emod_add_mul_ediv];linear_combination h

theorem errors {a q r s α : ℝ} (hq : 0<q) (hs : 0 ≤ s) (sq : s ≤ q)
    (det : a*s-q*r=1) (small : |q*(a-α*q)|≤1) :
    let e := q*(a-α*q)
    let f := q*(r-α*s)
    |e|≤1 ∧ |f|≤2 ∧ 1≤|e|+|f| := by
  let e := q*(a-α*q)
  let f := q*(r-α*s)
  change |e|≤1 ∧ |f|≤2 ∧ 1≤|e|+|f|
  have identity : f=s/q*e-1 := by
    dsimp [f,e]
    field_simp
    linear_combination -det
  have rat : 0 ≤ s/q := div_nonneg hs hq.le
  have maxr : s/q≤1 := (div_le_one hq).mpr sq
  have fe : |s/q*e|≤|e| := by
    rw [abs_mul,abs_of_nonneg rat]
    exact mul_le_of_le_one_left (abs_nonneg _) maxr
  have emax : |e|≤1 := small
  have triangle := abs_sub_le (s/q*e) 0 1
  simp only [sub_zero,zero_sub,abs_neg,abs_one] at triangle
  have sum : 1≤|s/q*e|+|f| := by
    have h := abs_sub_le (s/q*e) 0 f
    have diff : s/q*e-f=1 := by linarith only [identity]
    simpa only [diff,abs_one,sub_zero,zero_sub,abs_neg] using h
  refine ⟨small,?_,by linarith⟩
  rw [identity]
  linarith

private theorem first {e f T A B : ℝ} (hp : 0≤T)
    (he : 1/2≤|e|) (em : |e|≤2) (fm : |f|≤2)
    (al : T≤A) (au : A≤2*T) (bl : T≤B) (bu : B≤2*T) :
    4*T≤|(A+15*T)*e+B*f| ∧ |(A+15*T)*e+B*f|≤38*T := by
  have apos : 0≤A+15*T := by linarith
  have bpos := hp.trans bl
  have lo := mul_le_mul_of_nonneg_left he apos
  have hi := mul_le_mul_of_nonneg_left em apos
  have ty := mul_le_mul_of_nonneg_left fm bpos
  have upper := abs_add_le ((A+15*T)*e) (B*f)
  have lower := abs_sub_le ((A+15*T)*e+B*f) 0 (B*f)
  rw [add_sub_cancel_right] at lower
  simp only [zero_sub,sub_zero,abs_neg,abs_mul,abs_of_nonneg apos,abs_of_nonneg bpos] at lower upper
  constructor <;> linarith

theorem rectangle {e f T : ℝ} (tp : 0≤T) (em : |e|≤1) (fm : |f|≤2) (both : 1≤|e|+|f|) :
    ∃ i j : ℝ, (i=15*T ∧ j=0 ∨ i=0 ∧ j=15*T) ∧
    ∀ A B : ℝ, T≤A → A≤2*T → T≤B → B≤2*T →
      4*T≤|(A+i)*e+(B+j)*f| ∧ |(A+i)*e+(B+j)*f|≤38*T := by
  by_cases ee : 1/2≤|e|
  · refine ⟨15*T,0,Or.inl ⟨rfl,rfl⟩,?_⟩
    intro A B al au bl bu
    simpa using first tp ee (em.trans (by norm_num)) fm al au bl bu
  · refine ⟨0,15*T,Or.inr ⟨rfl,rfl⟩,?_⟩
    intro A B al au bl bu
    simpa [add_comm] using first tp (show 1/2≤|f| by linarith) fm (em.trans (by norm_num)) bl bu al au

#print axioms companion
#print axioms errors
#print axioms rectangle
end ThreeCubesResearch.CuspApproximationBasis
