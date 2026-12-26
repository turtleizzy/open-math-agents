import Dec26DivideCore
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! Dividing by a varying Eisenstein factor.
The norm divisibility and one scalar equation force integral coordinates. -/
namespace ThreeCubesResearch.NormDivision
open EisensteinResidual QuadraticAlgebra

def sum (A : Eis) := A.re+A.im

theorem sum_cubes (A : Eis) : sum A * A.norm=A.re^3+A.im^3 := by
  rw [norm_formula]
  unfold sum
  ring

theorem scalar (A L : Eis) :
    sum (A*star L) = (L.re-2*L.im)*A.re+(L.re+L.im)*A.im := by
  simp only [sum,re_mul,im_mul,re_star,im_star]
  ring

private theorem cancel_three {d x : ℤ} (hd : d≠0) (h : d^2∣3*x^2) : d∣x := by
  obtain ⟨k,e⟩ := h
  have h' : d^2∣(3*x)^2 := ⟨3*k,by linear_combination 3*e⟩
  obtain ⟨a,ha⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp h'
  have h3 : 3∣a^2 := by
    refine ⟨k,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination 3*e - (3*x+d*a)*ha
  obtain ⟨b,hb⟩ := Int.prime_three.dvd_of_dvd_pow h3
  exact ⟨b,by apply mul_left_cancel₀ (by decide : (3:ℤ)≠0); linear_combination ha + d*hb⟩

theorem square_division {B : Eis} {d : ℤ} (hd : d≠0)
    (hs : d^2∣sum B) (hn : d^2∣B.norm) : d∣B.re ∧ d∣B.im := by
  have r : d^2∣3*B.re^2 := by
    rw [show 3*B.re^2=B.norm+(2*B.re-B.im)*sum B by
      rw [norm_formula];unfold sum; ring]
    exact dvd_add hn (dvd_mul_of_dvd_right hs _)
  have hx := cancel_three hd r
  have dsum := dvd_trans (dvd_pow_self d (by decide : (2:ℕ)≠0)) hs
  exact ⟨hx,(dvd_add_right hx).mp dsum⟩

/-- Without any primitivity or coprimality hypothesis. -/
theorem divide {m : ℤ} {A L : Eis} (hl : L≠0)
    (hd : L.norm∣A.norm) (h : sum (A*star L)=m*L.norm^2) :
    ∃ C : Eis, A=C*L ∧ sum C=m*L.norm := by
  have hn := (norm_pos hl).ne'
  have hq : L.norm^2∣(A*star L).norm := by
    rw [map_mul,norm_star,pow_two]
    exact mul_dvd_mul hd (dvd_refl _)
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := square_division hn ⟨m,h.trans (mul_comm _ _)⟩ hq
  let C : Eis := ⟨x,y⟩
  have e : A*star L = C*algebraMap ℤ Eis L.norm := by
    ext
    · simpa [C,re_mul,mul_comm] using hx
    · simpa [C,im_mul,mul_comm] using hy
  have st : star L≠0 := fun hs => hl (by simpa using congrArg star hs)
  refine ⟨C,mul_right_cancel₀ st ?_,?_⟩
  · rw [e,algebraMap_norm_eq_mul_star,mul_assoc]
  · unfold sum at h
    rw [hx,hy] at h
    change x+y=m*L.norm
    apply mul_left_cancel₀ hn
    linear_combination h

theorem divide_iff {m : ℤ} {A L : Eis} (hl : L≠0) :
    (L.norm∣A.norm ∧ sum (A*star L)=m*L.norm^2) ↔
    ∃ C : Eis, A=C*L ∧ sum C=m*L.norm := by
  refine ⟨fun h => divide hl h.1 h.2,?_⟩
  rintro ⟨C,rfl,h⟩
  refine ⟨⟨C.norm,by rw [map_mul,mul_comm]⟩,?_⟩
  rw [mul_assoc,←algebraMap_norm_eq_mul_star]
  unfold sum at h ⊢
  simp [re_mul,im_mul]
  linear_combination L.norm*h

#print axioms scalar
#print axioms square_division
#print axioms divide_iff

end ThreeCubesResearch.NormDivision
