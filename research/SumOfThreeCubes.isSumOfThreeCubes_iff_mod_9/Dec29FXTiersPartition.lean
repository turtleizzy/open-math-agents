import Dec29FXHorocycleMoment

/-! An integral form of the partition by projective classes. -/
namespace ThreeCubesResearch.FX.Tiers

variable {x y u v m j n l D R t s : ℤ}

def row (x y m n : ℤ) : ℤ := x * m + y * n

theorem row_wedge
    (hb : m*l - j*n = D) :
    row x y m n * row u v j l - row x y j l * row u v m n =
      D * (x*v-y*u) := by
  rw [←hb]
  unfold row
  ring

theorem projective_class
    (hb : m*l - j*n = D) (hd : D ≠ 0)
    (hp : IsCoprime (D*R) (row x y m n))
    (hq : IsCoprime (D*R) (row u v m n))
    (ht : D*R ∣ row x y j l - row x y m n * t)
    (hs : D*R ∣ row u v j l - row u v m n * s) :
    (D*R ∣ s-t) ↔ R ∣ x*v-y*u := by
  have h : D*R ∣ D*(x*v-y*u)-row x y m n * (row u v m n * (s-t)) := by
    rw [←row_wedge hb]
    convert dvd_sub (dvd_mul_of_dvd_right hs (row x y m n))
      (dvd_mul_of_dvd_right ht (row u v m n)) using 1 <;> try rfl
    ring
  constructor
  · intro hst
    have h' := dvd_add h (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right hst (row u v m n)) (row x y m n))
    rw [sub_add_cancel] at h'
    exact (mul_dvd_mul_iff_left hd).mp h'
  · intro hv
    have h' := dvd_sub (mul_dvd_mul (dvd_refl D) hv) h
    rw [sub_sub_cancel] at h'
    exact hq.dvd_of_dvd_mul_left (hp.dvd_of_dvd_mul_left h')

theorem row_character (x y m j n l t g b : ℤ) :
    row x y (m*g+(j-m*t)*b) (n*g+(l-n*t)*b) =
    row x y m n * g + (row x y j l - row x y m n * t) * b := by
  unfold row
  ring

theorem transfer_character {K L B a a' b : ℤ}
    (hb : B ∣ D^2)
    (hm : B ∣ K - (m*a+(j-m*t)*b))
    (hn : B ∣ L - (n*a+(l-n*t)*b))
    (h : B ∣ row x y j l - row x y m n * s)
    (ha : D^2 ∣ a'-a-(s-t)*b) :
    B ∣ row x y K L - row x y m n * a' := by
  have h₀ : B ∣ row x y K L - row x y (m*a+(j-m*t)*b) (n*a+(l-n*t)*b) := by
    convert dvd_add (dvd_mul_of_dvd_right hm x) (dvd_mul_of_dvd_right hn y)
      using 1 <;> try rfl
    unfold row
    ring
  rw [row_character] at h₀
  convert dvd_sub (dvd_add h₀ (dvd_mul_of_dvd_left h b))
    (dvd_mul_of_dvd_right (hb.trans ha) (row x y m n)) using 1 <;> try rfl
  ring

#print axioms row_wedge
#print axioms projective_class
#print axioms row_character
#print axioms transfer_character

end ThreeCubesResearch.FX.Tiers
