import Dec27IDSameComplete

/-! When the overlap exceeds one, all three affine points are distinct. -/
namespace ThreeCubesResearch.ID.Same
open HardQuadraticSecant (Mark On Aligned)
open MixedResolventChord (d)

variable {a u v b w c n x y z : ℤ} {P Q : Mark ℤ}

theorem Row.distinct (h : Row a u v b w c n x y z) (hb : ¬(3:ℤ)∣b)
    (ha : ¬(3:ℤ)∣a) (hab : IsCoprime a b) (hn : Squarefree n)
    (hl : ¬IsUnit b) :
    ∃ P Q : Mark ℤ, P.den≠0 ∧ Q.den≠0 ∧ On n P ∧ On n Q ∧ On n (last x y z) ∧
      Aligned P Q (last x y z) ∧ common P Q b ∧ ¬clears P 1 ∧ ¬clears Q 1 ∧
      P.z*Q.den≠Q.z*P.den := by
  obtain ⟨hp,hu⟩ := h.primitive hb ha hab hn
  obtain ⟨hd,he⟩ := h.nonzero hb ha hab hn
  obtain ⟨h1,h2,h3,h4⟩ := hp.chord
  obtain ⟨hP,hQ⟩ := (hp.common b).mpr (dvd_refl b)
  refine ⟨_,_,mul_ne_zero hp.bn hd,mul_ne_zero hp.bn he,h1,h2,h3,h4,hp.common,
    fun hc => hl (isUnit_of_dvd_one (hP 1 hc)),fun hc => hl (isUnit_of_dvd_one (hQ 1 hc)),?_⟩
  intro eq
  let j := -3*u*a^3-b*x
  change b*c*d j (a*c)*(b*(u*d j (a*c)-c^3))= -b*c*(u*d j (a*c)+n)*(b*d j (a*c)) at eq
  have hv : 2*u*d j (a*c)+n-c^3=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hp.bn) hp.cn) hd)
    linear_combination eq
  have hu0 : u≠0 := by intro hv';exact hu (by simp [hv'])
  have hx : u^2*b^6=a^2*c^2 := by
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (3:ℤ)≠0) hu0)
    unfold j at hv
    linear_combination 4*hv-hp.level_eq-2*u*hp.d_eq
  have hnc : n=c*c*(c-2*u*a^2) := by
    apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
    linear_combination hp.level_eq+u*hx
  have hh : IsUnit c := hn c ⟨c-2*u*a^2,hnc⟩
  apply hl
  apply isUnit_of_dvd_one
  apply dvd_trans (b:=c^2)
  · apply (show IsCoprime b (a^2) from hab.symm.pow_right).dvd_of_dvd_mul_left
    rw [←hx]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : (6:ℕ)≠0)) _
  exact (hh.pow 2).dvd

#print axioms Row.distinct

end ThreeCubesResearch.ID.Same
