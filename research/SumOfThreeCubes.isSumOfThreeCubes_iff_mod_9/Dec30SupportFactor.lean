import Dec30SupportBoth
import Dec30AxesHorizontal

/-! A fixed multiple of the coordinate difference ideal over every mixed modulus. -/
namespace ThreeCubesResearch.Support

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder Axes
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {q h j : ℕ} {x y M : ℤ}

theorem bound (f : Fixed n D A E T) (w : Primes p ℓ)
    (a : ¬Agrees D A T p 0) (c : ¬Agrees D A T ℓ 0) :
    ∃ M : ℤ, 0< M ∧ ∀ B : ℕ, Smooth p ℓ B → ∀ q : ℕ, 0< q → B∣q →
      ∃ u : ℤ, (B:ℤ)∣M-u*(A 0-D*T q 0) := by
  unfold Agrees at a c
  push Not at a c
  obtain ⟨i,r⟩ := a
  obtain ⟨j,s⟩ := c
  have hp := w.left.pos
  have hq := w.right.pos
  refine ⟨↑(p^i*ℓ^j:ℕ),by positivity,fun B z q t v => ?_⟩
  apply ref_of_gcd
  let X := A 0-D*T q 0
  have d := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (B:ℤ) X)
  have e := Int.gcd_dvd_right (B:ℤ) X
  rcases choose_side (i:=i) (j:=j) (Axes.piece w.left w.right z d) with k|k|k
  · exact (differs_above f w.left t (k.trans (d.trans v)) r
      ((Int.natCast_dvd_natCast.mpr k).trans e)).elim
  · exact (differs_above f w.right t (k.trans (d.trans v)) s
      ((Int.natCast_dvd_natCast.mpr k).trans e)).elim
  · exact k

theorem fifth {u : ℤ} (v : (B:ℤ)∣M-u*x) (z : (B:ℤ)∣y*x^5) :
    (B:ℤ)∣y*M^5 := by
  have t := (Int.modEq_iff_dvd.mpr v).pow 5
  have s := Int.modEq_iff_dvd.mp ((Int.ModEq.refl y).mul t)
  rw [mul_pow,mul_left_comm y (u^5)] at s
  exact (dvd_sub_left (dvd_mul_of_dvd_right z _)).mp s

#print axioms bound
#print axioms fifth

end ThreeCubesResearch.Support
