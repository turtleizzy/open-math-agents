import Dec30QCTrigonal
import Mathlib.NumberTheory.FLT.Three

/-! Rational affine poles at a noncube level have z = g/2 and n = 3z³. -/
namespace ThreeCubesResearch.QC

namespace Pole

theorem fermat (w q : ℚ) :
    (9*w^3-4*q-1)^3+(4*q+1)^3-(3*w*(q+1))^3 = -27*w^3*F w q := by
  unfold F
  ring

private theorem not21 (x : ℚ) : x^2 ≠ 21 := by
  intro h
  have hs : IsSquare (↑(21:ℕ):ℚ) := by
    norm_num only [Nat.cast_ofNat]
    rw [← h]
    exact IsSquare.sq x
  obtain ⟨z,hz⟩ := Rat.isSquare_natCast_iff.mp hs
  rcases le_or_gt z 4 with h|h
  · have := Nat.mul_le_mul h h
    omega
  have := Nat.mul_le_mul (show 5 ≤ z by omega) (show 5 ≤ z by omega)
  omega

private theorem not13 (x : ℚ) : x^2 ≠ 13 := by
  intro h
  have hs : IsSquare (↑(13:ℕ):ℚ) := by
    norm_num only [Nat.cast_ofNat]
    rw [← h]
    exact IsSquare.sq x
  obtain ⟨z,hz⟩ := Rat.isSquare_natCast_iff.mp hs
  rcases le_or_gt z 3 with h|h
  · have := Nat.mul_le_mul h h
    omega
  have := Nat.mul_le_mul (show 4 ≤ z by omega) (show 4 ≤ z by omega)
  omega

theorem trigonal_rat {w q : ℚ} (hf : F w q=0) (hn : ∀ x : ℚ, w^3-q ≠ x^3) :
    2*w=1 ∧ w^3-q=3*w^3 := by
  have hw : w ≠ 0 := by
    rintro rfl
    have hq : q ≠ 0 := by intro h;exact hn 0 (by rw [h];norm_num)
    have hg : q*(q^2-13*q-5)=0 := by unfold F at hf;linear_combination hf
    have he := (mul_eq_zero.mp hg).resolve_left hq
    exact not21 ((2*q-13)/3) (by linear_combination 4*he/9)
  let X := 9*w^3-4*q-1
  let Y := 4*q+1
  let T := 3*w*(q+1)
  have ht : X^3+Y^3=T^3 := by
    apply sub_eq_zero.mp
    change (9*w^3-4*q-1)^3+(4*q+1)^3-(3*w*(q+1))^3=0
    rw [fermat,hf,mul_zero]
  have hT : T ≠ 0 := by
    intro h
    have he : X = -Y := (show Odd 3 by decide).pow_injective (by
      rw [h] at ht;linear_combination ht)
    have ha : (9:ℚ)*w^3=0 := by unfold X Y at he;linear_combination he
    exact (mul_ne_zero (by norm_num) (pow_ne_zero 3 hw)) ha
  have hxy : X=0 ∨ Y=0 := by
    by_contra! h
    exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree)
      X Y T h.1 h.2 hT ht
  have hv : X+Y=T := by
    apply (show Odd 3 by decide).pow_injective
    rcases hxy with h|h
    · simpa [h] using ht
    · simpa [h] using ht
  have hu : 3*w*(3*w^2-q-1)=0 := by unfold X Y T at hv;linear_combination hv
  have hq := (mul_eq_zero.mp hu).resolve_left (mul_ne_zero (by norm_num) hw)
  rcases hxy with h|h
  · unfold X at h
    have hy : (w-1)*(3*w^2-w-1)=0 := by linear_combination h/3-4*hq/3
    rcases mul_eq_zero.mp hy with hl|hr
    · exact False.elim (hn (-1) (by linear_combination hq+(w^2-2*w-2)*hl))
    exact False.elim (not13 (6*w-1) (by linear_combination 12*hr))
  unfold Y at h
  have hy : (2*w-1)*(2*w+1)=0 := by linear_combination h/3+4*hq/3
  rcases mul_eq_zero.mp hy with hl|hr
  · exact ⟨sub_eq_zero.mp hl, by linear_combination hq+(-w^2-2*w-1)*hl⟩
  exact False.elim (hn (1/2) (by linear_combination hq+(w^2/2-7*w/4+7/8)*hr))

theorem rational {n z g : ℚ} (hn : ∀x : ℚ, n ≠ x^3) (hp : delta n z g=0) :
    g = 2*z ∧ n=3*z^3 := by
  have hg : g ≠ 0 := by
    rintro rfl
    have h : (z^3-n)^3=0 := by unfold delta at hp;linear_combination hp
    exact hn z (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)).symm
  obtain ⟨hf,ha⟩ := project (n:=n) (z:=z) hg
  rw [hp,zero_div] at hf
  have hnc : ∀x : ℚ, (z/g)^3-(z^3-n)/g^3 ≠ x^3 := by
    rw [ha]
    intro x h
    exact hn (x*g) (by rw [mul_pow];exact (div_eq_iff (pow_ne_zero _ hg)).mp h)
  obtain ⟨h,h'⟩ := trigonal_rat hf hnc
  rw [ha] at h'
  field_simp at h h'
  exact ⟨by linear_combination -h, by linear_combination h'⟩

#print axioms fermat
#print axioms trigonal_rat
#print axioms rational

end Pole

end ThreeCubesResearch.QC
