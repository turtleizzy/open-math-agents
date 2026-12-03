import Mathlib.NumberTheory.FLT.Three
import Mathlib.Tactic

/-! Integer recovery from the congruence in a total-sum plane and the
rational zeros of the dual Fermat sextic. -/
namespace ThreeCubesResearch.TotalSumSpectralStrip

def cubic {R : Type*} [CommRing R] (s x y : R) : R := x^3+y^3+(s-x-y)^3

theorem mod_plane (l d x y : ℤ) : d ∣ cubic (l*d) x y+3*x*y*(x+y) := by
  refine ⟨l*((l*d)^2-3*(l*d)*(x+y)+3*(x+y)^2),?_⟩
  unfold cubic
  ring

theorem strip_recovers (l d x y n : ℤ) (hd : 0<d) (hn : 2*|n|<d)
    (hc : d ∣ -3*x*y*(x+y)-n) (hw : 2*|cubic (l*d) x y|<d) :
    cubic (l*d) x y=n := by
  have div : d∣cubic (l*d) x y-n := by
    have hp := dvd_add (mod_plane l d x y) hc
    rwa [show cubic (l*d) x y+3*x*y*(x+y)+(-3*x*y*(x+y)-n)=cubic (l*d) x y-n by ring] at hp
  obtain ⟨k,hk⟩ := div
  have hab : |cubic (l*d) x y-n|<d := by linarith [abs_sub (cubic (l*d) x y) n]
  rw [hk,abs_mul,abs_of_pos hd,mul_comm] at hab
  have := (mul_lt_mul_iff_left₀ hd).mp (show |k| * d<1*d by simpa)
  have z : k=0 := abs_eq_zero.mp (by have := abs_nonneg k; omega)
  simp [z] at hk
  omega

theorem scaling (l d x y : ℝ) (hd : d≠0) :
    cubic l (x/d) (y/d)*d^3=cubic (l*d) x y := by
  unfold cubic
  field_simp

def dual {R : Type*} [CommRing R] (a b c : R) : R :=
  (a^3+b^3+c^3)^2-4*(a^3*b^3+a^3*c^3+b^3*c^3)

theorem dual_square {R : Type*} [CommRing R] (x y z : R) :
    dual (x^2) (y^2) (z^2) =
    (x^3+y^3+z^3)*(x^3+y^3-z^3)*(x^3-y^3+z^3)*(x^3-y^3-z^3) := by
  unfold dual
  ring

private theorem nonzero_signed_cube {a b c : ℚ} (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    a^3+b^3+c^3≠0 := by
  intro h
  exact fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree a b (-c) ha hb
    (neg_ne_zero.mpr hc) (by linear_combination h)

private theorem no_rational_dual_unit {a b c : ℚ} (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (h : dual a b c=0) : False := by
  let y := (c^3-a^3-b^3)/(2*a*b)
  let z := (b^3-a^3-c^3)/(2*a*c)
  unfold dual at h
  have hy : y^2=a*b := by dsimp [y]; field_simp; linear_combination h
  have hz : z^2=a*c := by dsimp [z]; field_simp; linear_combination h
  have hy0 : y≠0 := by
    intro e
    exact (mul_ne_zero ha hb) (by simpa [e] using hy.symm)
  have hz0 : z≠0 := by
    intro e
    exact (mul_ne_zero ha hc) (by simpa [e] using hz.symm)
  have hd : dual (a^2) (y^2) (z^2)=0 := by
    rw [hy,hz]; unfold dual; linear_combination a^6*h
  rw [dual_square] at hd
  rcases (mul_eq_zero.mp hd) with hd|hd
  · rcases (mul_eq_zero.mp hd) with hd|hd
    · rcases (mul_eq_zero.mp hd) with hd|hd
      · exact nonzero_signed_cube ha hy0 hz0 hd
      · exact nonzero_signed_cube ha hy0 (neg_ne_zero.mpr hz0) (by linear_combination hd)
    · exact nonzero_signed_cube ha (neg_ne_zero.mpr hy0) hz0 (by linear_combination hd)
  · exact nonzero_signed_cube ha (neg_ne_zero.mpr hy0) (neg_ne_zero.mpr hz0) (by linear_combination hd)

theorem rational_dual {a b c : ℚ} (h : dual a b c=0) :
    (a=0 ∧ b=c) ∨ (b=0 ∧ a=c) ∨ (c=0 ∧ a=b) := by
  have eq {u v : ℚ} (hs : (u^3-v^3)^2=0) : u=v :=
    (show Odd 3 by decide).pow_injective (sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp hs))
  by_cases ha : a=0
  · subst a; exact Or.inl ⟨rfl,eq (by unfold dual at h; linear_combination h)⟩
  by_cases hb : b=0
  · subst b; exact Or.inr (Or.inl ⟨rfl,eq (by unfold dual at h; linear_combination h)⟩)
  by_cases hc : c=0
  · subst c; exact Or.inr (Or.inr ⟨rfl,eq (by unfold dual at h; linear_combination h)⟩)
  exact (no_rational_dual_unit ha hb hc h).elim

theorem rational_intercept {l u v t : ℚ} (hl : l≠0)
    (h : dual (l*u-t) (l*v-t) (-t)=0) : u=0 ∨ v=0 ∨ u=v := by
  rcases rational_dual h with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  · exact Or.inr (Or.inl ((mul_eq_zero.mp (show l*v=0 by linarith)).resolve_left hl))
  · exact Or.inl ((mul_eq_zero.mp (show l*u=0 by linarith)).resolve_left hl)
  · apply Or.inr; apply Or.inr
    exact mul_left_cancel₀ hl (by linarith)

end ThreeCubesResearch.TotalSumSpectralStrip
#print axioms ThreeCubesResearch.TotalSumSpectralStrip.mod_plane
#print axioms ThreeCubesResearch.TotalSumSpectralStrip.strip_recovers
#print axioms ThreeCubesResearch.TotalSumSpectralStrip.scaling
#print axioms ThreeCubesResearch.TotalSumSpectralStrip.dual_square
#print axioms ThreeCubesResearch.TotalSumSpectralStrip.rational_dual
#print axioms ThreeCubesResearch.TotalSumSpectralStrip.rational_intercept
