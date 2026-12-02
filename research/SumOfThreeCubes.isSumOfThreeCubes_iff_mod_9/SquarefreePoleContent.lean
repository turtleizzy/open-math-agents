import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic

/-! Repeated factors of a chart denominator divide its content at every
squarefree specialization. Two independent repeated rational linear
factors bound both integer parameters. -/
namespace ThreeCubesResearch.SquarefreePoleContent

theorem int_divides_content {u g D : ℤ} (sq : Squarefree D.natAbs) (rep : u^2∣g*D) : u∣g :=
  (Int.squarefree_natAbs.mp sq).dvd_of_squarefree_of_mul_dvd_mul_left (by simpa only [pow_two] using rep)

private theorem bounded {u R : ℤ} (dvd : u∣R) (rn : R≠0) : |u|≤|R| := by
  simpa only [← Int.natCast_natAbs] using
    (show (u.natAbs:ℤ)≤(R.natAbs:ℤ) by exact_mod_cast Int.natAbs_le_of_dvd_ne_zero dvd rn)

theorem two_linear {a b c d u v D g R : ℤ} (sq : Squarefree D.natAbs)
    (cap : g∣R) (rn : R≠0) (ind : a*d-b*c≠0)
    (first : (a*u+b*v)^2∣g*D) (second : (c*u+d*v)^2∣g*D) :
    |u|≤(|d|+|b|)*|R| ∧ |v|≤(|a|+|c|)*|R| := by
  have ha := bounded ((int_divides_content sq first).trans cap) rn
  have hb := bounded ((int_divides_content sq second).trans cap) rn
  have pos : 1≤|a*d-b*c| := by have h := abs_pos.mpr ind;omega
  have one (z:ℤ) : |z|≤|(a*d-b*c)*z| := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right pos (abs_nonneg z)
  constructor
  · apply (one u).trans
    rw [show (a*d-b*c)*u=d*(a*u+b*v)-b*(c*u+d*v) by ring]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul,add_mul]
    gcongr
  · apply (one v).trans
    rw [show (a*d-b*c)*v=a*(c*u+d*v)-c*(a*u+b*v) by ring]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul,add_mul]
    gcongr

/-- An arbitrary additional denominator function is allowed. Bounded chart
content and two independent repeated rational poles suffice for finiteness. -/
theorem finite_two_linear (a b c d R : ℤ) (D₀ : ℤ → ℤ → ℤ) (rn : R≠0) (ind : a*d-b*c≠0) :
    {D : ℤ | Squarefree D.natAbs ∧ ∃ u v g : ℤ, g∣R ∧ g≠0 ∧ D₀ u v=g*D ∧
      (a*u+b*v)^2∣D₀ u v ∧ (c*u+d*v)^2∣D₀ u v}.Finite := by
  let U := (|d|+|b|)*|R|
  let V := (|a|+|c|)*|R|
  let S := Set.Icc (-U) U ×ˢ Set.Icc (-V) V
  have fs : S.Finite := Set.finite_Icc _ _ |>.prod (Set.finite_Icc _ _)
  have mapfinite := (fs.prod (Set.finite_Icc (-|R|) |R|)).image
    (fun z : (ℤ×ℤ)×ℤ => D₀ z.1.1 z.1.2 / z.2)
  apply mapfinite.subset
  rintro D ⟨sq,u,v,g,cap,gn,raw,h₁,h₂⟩
  have bounds := two_linear sq cap rn ind (raw ▸ h₁) (raw ▸ h₂)
  refine ⟨((u,v),g),⟨⟨abs_le.mp bounds.1,abs_le.mp bounds.2⟩,abs_le.mp (bounded cap rn)⟩,?_⟩
  dsimp
  rw [raw,Int.mul_ediv_cancel_left _ gn]

#print axioms two_linear
#print axioms finite_two_linear
end ThreeCubesResearch.SquarefreePoleContent
