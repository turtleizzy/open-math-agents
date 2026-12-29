import Dec29ICNHallLift

/-! Clearing a second parameter in the negative polynomial family. -/
namespace ThreeCubesResearch.ICN.Hall.Hom

def R {α : Type*} [CommRing α] (a b : α) :=
  63*a^24 + 280*a^18*(4*b)^6 + 672*a^12*(4*b)^12 + 768*a^6*(4*b)^18 + 512*(4*b)^24

def S {α : Type*} [CommRing α] (a b : α) :=
  3*a^18 + 20*a^12*(4*b)^6 + 32*a^6*(4*b)^12 + 32*(4*b)^18

def L (a b : ℤ) := -a^69*(a^6+6656*b^6)

def X (a b : ℤ) := (4*b)^4*a^21+b*(R a b / 9)

def Y (a b : ℤ) := (4*b)^4*a^21-b*(R a b / 9)

def Z (a b : ℤ) := -a^7*(S a b / 3)

theorem raw (a b : ℤ) :
    (9*(4*b)^4*a^21+b*R a b)^3 + (9*(4*b)^4*a^21-b*R a b)^3 +
    (-3*a^7*S a b)^3 = 729*L a b := by
  unfold R S L
  ring

theorem clear {a : ℤ} (ha : 3 ∣ a-1) (b : ℤ) :
    R a b = 9*(R a b / 9) ∧ S a b = 3*(S a b / 3) := by
  obtain ⟨d,hd⟩ := ha
  rw [show a = 1+3*d by omega]
  constructor
  · symm
    apply Int.mul_ediv_cancel'
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp
    unfold R
    push_cast
    exact (show ∀ u v : ZMod 9, R (1+3*u) v = 0 by decide +kernel) _ _
  symm
  apply Int.mul_ediv_cancel'
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
  unfold S
  push_cast
  exact (show ∀ u v : ZMod 3, S (1+3*u) v = 0 by decide +kernel) _ _

theorem exact_level {a : ℤ} (ha : 3 ∣ a-1) (b : ℤ) :
    X a b ^ 3 + Y a b ^ 3 + Z a b ^ 3 = L a b := by
  have h := raw a b
  rw [(clear ha b).1, (clear ha b).2] at h
  unfold X Y Z
  apply mul_left_cancel₀ (show (729:ℤ) ≠ 0 by decide)
  linear_combination h

theorem bezout (a b : ℤ) :
    L a b + 13*a^48*b^2*(X a b+Y a b) = -a^75 := by
  unfold L X Y
  ring

theorem coprime_left {a b : ℤ} (ha : 3 ∣ a-1) (hc : IsCoprime a (2*b)) :
    IsCoprime a (9*X a b) := by
  have h2 := hc.of_isCoprime_of_dvd_right (show (2:ℤ) ∣ 2*b from dvd_mul_right _ _)
  have hb := hc.of_isCoprime_of_dvd_right (show b ∣ 2*b from dvd_mul_left _ _)
  obtain ⟨k,l,h⟩ := (show IsCoprime a (2^57*b^25) from h2.pow_right.mul_right hb.pow_right)
  let U := 9*(4*b)^4*a^20 + b*(63*a^23 + 280*a^17*(4*b)^6 +
    672*a^11*(4*b)^12 + 768*a^5*(4*b)^18)
  have r := (clear ha b).1
  have w : 9*X a b = 2^57*b^25 + U*a := by
    unfold X U
    unfold R at *
    linear_combination -b*r
  exact ⟨k-l*U,l,by rw [w]; linear_combination h⟩

theorem primitive {a b m : ℤ} (ha : 3 ∣ a-1) (hc : IsCoprime a (2*b))
    (hx : m ∣ X a b) (hy : m ∣ Y a b) (hz : m ∣ Z a b) : m ∣ 1 := by
  have v : m ∣ L a b := by
    rw [←exact_level ha b]
    exact dvd_add (dvd_add (dvd_pow hx (by decide : 3 ≠ 0)) (dvd_pow hy (by decide)))
      (dvd_pow hz (by decide))
  have u := dvd_add v (dvd_mul_of_dvd_right (dvd_add hx hy) (13*a^48*b^2))
  rw [bezout, dvd_neg] at u
  obtain ⟨i,j,h⟩ := (show IsCoprime (a^75) (9*X a b) from (coprime_left ha hc).pow_left)
  rw [←h]
  exact dvd_add (dvd_mul_of_dvd_right u _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hx _) _)

#print axioms raw
#print axioms clear
#print axioms exact_level
#print axioms bezout
#print axioms coprime_left
#print axioms primitive
end ThreeCubesResearch.ICN.Hall.Hom
