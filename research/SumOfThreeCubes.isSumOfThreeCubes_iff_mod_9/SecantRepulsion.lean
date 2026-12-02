import CubeDescentFamily
import FiniteDenominators
import Mathlib.NumberTheory.FLT.Three

/-! A least denominator exists for every admissible target. Its separation
from a second rational point can be measured by two integer polar forms.
The common factors of the forms participate in the descent. -/

namespace ThreeCubesResearch.SecantRepulsion

open CubeDescentFamily

def LeastDenominator (n d : ℤ) : Prop :=
  ∀ (P : Vector) (s : ℤ), s≠0 → total P=n*s^3 → d≤|s|

def difference (P Q : Vector) (d e : ℤ) : Vector := fun j => e*P j-d*Q j

def mixed (n : ℤ) (P Q : Vector) (d e : ℤ) := polar P Q-n*d^2*e

theorem least_exists (n : ℤ) (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    ∃ (d : ℤ) (P : Vector), 0<d ∧ total P=n*d^3 ∧ LeastDenominator n d := by
  classical
  let good (s : ℕ) := 0<s ∧ ∃ P : Vector, total P=n*(s:ℤ)^3
  obtain ⟨D,hD,_,x,y,z,hxyz⟩ := FiniteDenominators.avoid n hn 1 (by decide)
  have ex : ∃ s, good s := by
    refine ⟨D.toNat,by omega,![x,y,z],?_⟩
    simpa [total,Int.toNat_of_nonneg hD.le,mul_comm] using hxyz.symm
  obtain ⟨hδ,P,hP⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,P,by exact_mod_cast hδ,hP,?_⟩
  intro Q s hs hQ
  have g : good s.natAbs := by
    refine ⟨Int.natAbs_pos.mpr hs,?_⟩
    rcases le_or_gt 0 s with h | h
    · exact ⟨Q,by simpa [Int.natCast_natAbs,abs_of_nonneg h] using hQ⟩
    · refine ⟨fun j => -Q j,?_⟩
      rw [Int.natCast_natAbs,abs_of_neg h]
      unfold total at *
      linear_combination -hQ
  have := Nat.find_min' ex g
  simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr this)

theorem polar_difference {n d e : ℤ} {P Q : Vector} (hP : total P=n*d^3)
    (hQ : total Q=n*e^3) :
    total (difference P Q d e)=3*d*e*(d*mixed n Q P e d-e*mixed n P Q d e) := by
  unfold total difference mixed polar at *
  linear_combination e^3*hP-d^3*hQ

theorem third_point {n d e a b g : ℤ} {P Q : Vector}
    (hP : total P=n*d^3) (hQ : total Q=n*e^3)
    (ha : mixed n P Q d e=g*a) (hb : mixed n Q P e d=g*b) :
    total (fun j => b*P j-a*Q j)=n*(b*d-a*e)^3 := by
  have hm : b*mixed n P Q d e=a*mixed n Q P e d := by rw [ha,hb]; ring
  unfold total mixed polar at *
  linear_combination b^3*hP-a^3*hQ-3*a*b*hm

theorem separated {n d e g : ℤ} {P Q : Vector} (hd : 0<d) (he : 0<e) (hg : 0<g)
    (hP : total P=n*d^3) (hQ : total Q=n*e^3) (hmin : LeastDenominator n d)
    (ha : g ∣ mixed n P Q d e) (hb : g ∣ mixed n Q P e d)
    (hne : total (difference P Q d e)≠0) :
    3*d^2*e*g ≤ |total (difference P Q d e)| := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have hval : total (difference P Q d e)=(3*d*e*g)*(b*d-a*e) := by
    rw [polar_difference hP hQ,ha,hb]; ring
  have hs : b*d-a*e≠0 := fun h => hne (by rw [hval,h,mul_zero])
  have lower := hmin _ _ hs (third_point hP hQ ha hb)
  rw [hval,abs_mul,abs_of_pos (show 0<3*d*e*g by positivity)]
  calc
    3*d^2*e*g = 3*d*e*g*d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity)

theorem nonzero_difference {d e : ℤ} {P Q : Vector} (he : ¬e ∣ d)
    (hred : ∀ j, IsCoprime e (Q j)) : total (difference P Q d e)≠0 := by
  let D := difference P Q d e
  have each (j : Fin 3) : D j≠0 := by
    intro z
    apply he
    apply (hred j).dvd_of_dvd_mul_right
    exact ⟨P j,by dsimp [D,difference] at z; linear_combination -z⟩
  intro h
  exact (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree)
    (D 0) (D 1) (-(D 2)) (each 0) (each 1) (neg_ne_zero.mpr (each 2))
    (by change D 0^3+D 1^3+D 2^3=0 at h; linear_combination h)

/-- At coprime endpoint denominators, primitive polar coefficients expose
every common factor in the third projective point. -/
theorem common_factor_iff {P Q : Vector} {d e a b k : ℤ}
    (hde : IsCoprime d e) (hab : IsCoprime a b) (hs : k ∣ b*d-a*e) (j : Fin 3) :
    k ∣ b*P j-a*Q j ↔ k ∣ difference P Q d e j := by
  let W := b*P j-a*Q j
  let D := difference P Q d e j
  let s := b*d-a*e
  have h₁ : d*W=s*P j+a*D := by dsimp [W,D,s,difference]; ring
  have h₂ : e*W=s*Q j+b*D := by dsimp [W,D,s,difference]; ring
  have combine {u v t : ℤ} (c : IsCoprime u v) (hu : k ∣ u*t) (hv : k ∣ v*t) : k ∣ t := by
    obtain ⟨i,l,h⟩ := c
    have ht : t=i*(u*t)+l*(v*t) := by linear_combination -t*h
    rw [ht]; exact dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)
  constructor
  · intro hw
    apply combine hab
    · exact (dvd_add_right (dvd_mul_of_dvd_left hs (P j))).mp (h₁ ▸ dvd_mul_of_dvd_right hw d)
    · exact (dvd_add_right (dvd_mul_of_dvd_left hs (Q j))).mp (h₂ ▸ dvd_mul_of_dvd_right hw e)
  · intro hD
    apply combine hde
    · rw [h₁]; exact dvd_add (dvd_mul_of_dvd_left hs _) (dvd_mul_of_dvd_right hD _)
    · rw [h₂]; exact dvd_add (dvd_mul_of_dvd_left hs _) (dvd_mul_of_dvd_right hD _)

/-- The third secant point is integral precisely when its candidate
denominator divides three differences between the input coordinates. -/
theorem integral_criterion {n d e a b g : ℤ} {P Q : Vector}
    (hde : IsCoprime d e) (hab : IsCoprime a b) (hs : b*d-a*e≠0)
    (hP : total P=n*d^3) (hQ : total Q=n*e^3)
    (ha : mixed n P Q d e=g*a) (hb : mixed n Q P e d=g*b) :
    (∃ R : Vector, total R=n ∧ ∀ j, b*P j-a*Q j=(b*d-a*e)*R j) ↔
      ∀ j, b*d-a*e ∣ difference P Q d e j := by
  constructor
  · rintro ⟨R,_,hR⟩ j
    exact (common_factor_iff hde hab (dvd_refl _) j).mp ⟨R j,hR j⟩
  · intro hD
    have hW (j : Fin 3) := (common_factor_iff hde hab (dvd_refl _) j).mpr (hD j)
    choose R hR using hW
    refine ⟨R,?_,hR⟩
    have eqn := third_point hP hQ ha hb
    unfold total at eqn ⊢
    simp only [hR] at eqn
    apply mul_left_cancel₀ (pow_ne_zero 3 hs)
    linear_combination eqn

/-- Either 114 has an integral representation, or two is its least
possible positive denominator. -/
theorem least_two_114 (h : ¬SumOfThreeCubes.IsSumOfThreeCubes (114:ℤ)) :
    (∃ P : Vector, total P=114*(2:ℤ)^3) ∧ LeastDenominator 114 2 := by
  refine ⟨⟨![55956937,-14232281,-55648340],by change (55956937:ℤ)^3+(-14232281)^3+(-55648340)^3=114*2^3; norm_num⟩,?_⟩
  intro Q s hs hQ
  by_contra! lt
  obtain rfl | rfl : s=1 ∨ s= -1 := by
    rcases le_or_gt 0 s with h | h
    · rw [abs_of_nonneg h] at lt; omega
    · rw [abs_of_neg h] at lt; omega
  · exact h ⟨Q 0,Q 1,Q 2,by simpa [total] using hQ.symm⟩
  · refine h ⟨-Q 0,-Q 1,-Q 2,?_⟩
    unfold total at hQ
    linear_combination hQ

end ThreeCubesResearch.SecantRepulsion
