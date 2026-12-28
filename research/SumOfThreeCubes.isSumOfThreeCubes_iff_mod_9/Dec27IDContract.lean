import Dec27IDCyclic

/-! A denominator descent on the cyclic binary cubic.
The seeds are U and V/D with equal cubic value. Their negative sum is a third
point of the same value. The resulting binary cubic equation, with integral
level and two unit conditions modulo D, gives two new representations whose
denominators are coprime factors of D. -/

namespace ThreeCubesResearch.ID.Cyclic

open SumOfThreeCubes

def L (D A C X Y : ℤ) := D*A*(X^3-3*X*Y^2+Y^3)+C*X*Y*(X-Y)

structure Pair (D x y z u v w : ℤ) : Prop where
  left : F u v w=D^3*F x y z
  right : F (D*x+u) (D*y+v) (D*z+w)=-(D^3*F x y z)

variable {D A C X Y n x y z u v w : ℤ}

theorem radial {a b c d : ℤ} (hp : a*x+b*y+c*z=0) (hd : 3*d^2=delta a b c) :
    Pair (2*d) x y z (B a b c x y z-d*x) (B b c a y z x-d*y) (B c a b z x y-d*z) := by
  refine ⟨rotation hp hd, ?_⟩
  have h := rotation hp (d := -d) (by rw [neg_sq, hd])
  unfold F at *
  linear_combination h

theorem Pair.eval (h : Pair D x y z u v w) (X Y : ℤ) :
    F (D*X*x+Y*u) (D*X*y+Y*v) (D*X*z+Y*w) =
    D^2 * L D (F x y z) (3*polar x y z u v w) X Y := by
  have hf := h.left
  have hg := h.right
  unfold L F polar at *
  linear_combination (Y^3-X*Y^2)*hf + (X*Y^2)*hg

theorem Pair.level (h : Pair D x y z u v w) (hD : D≠0) :
    F (D*X*x+Y*u) (D*X*y+Y*v) (D*X*z+Y*w) = D^3*n ↔
    L D (F x y z) (3*polar x y z u v w) X Y = D*n := by
  rw [h.eval, show D^3*n=D^2*(D*n) by ring, mul_right_inj' (pow_ne_zero 2 hD)]

theorem Pair.clear {d e : ℤ} (h : Pair D x y z u v w) (hD : D≠0)
    (hn : L D (F x y z) (3*polar x y z u v w) X Y = D*n)
    (hde : D=d*e) (he : e ∣ Y) : IsSumOfThreeCubes (d^3*n) := by
  obtain ⟨q,hq⟩ := he
  have h0 : e ≠ 0 := right_ne_zero_of_mul (hde ▸ hD : d*e ≠ 0)
  refine ⟨d*X*x+q*u,d*X*y+q*v,d*X*z+q*w,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 3 h0)
  have hl := (h.level hD).mpr hn
  rw [hde,hq] at hl
  unfold F at hl
  linarith only [hl]

theorem rotate₁ (D A C X Y : ℤ) : L D A C (-Y) (X-Y) = L D A C X Y := by
  unfold L
  ring

theorem rotate₂ (D A C X Y : ℤ) : L D A C (Y-X) (-X) = L D A C X Y := by
  unfold L
  ring

theorem divides (hn : L D A C X Y = D*n)
    (hC : IsCoprime D C) (hY : IsCoprime D Y) : D ∣ X*(X-Y) := by
  apply (hC.mul_right hY).dvd_of_dvd_mul_left
  use n - A*(X^3-3*X*Y^2+Y^3)
  unfold L at hn
  linear_combination hn

theorem factor (hn : L D A C X Y = D*n)
    (hC : IsCoprime D C) (hY : IsCoprime D Y) :
    ∃ d e : ℤ, D=d*e ∧ IsCoprime d e ∧ d ∣ X ∧ e ∣ X-Y := by
  obtain ⟨d,e,hd,he,hde⟩ := exists_dvd_and_dvd_of_dvd_mul (divides hn hC hY)
  refine ⟨d,e,hde,?_,hd,he⟩
  obtain ⟨m,hm⟩ := hd
  obtain ⟨s,hs⟩ := he
  obtain ⟨i,j,hi⟩ := hY
  refine ⟨i*e+j*m,-j*s,?_⟩
  rw [hde] at hi
  linear_combination hi + j*hs - j*hm

theorem Pair.contract (h : Pair D x y z u v w) (hD : D≠0)
    (hn : L D (F x y z) (3*polar x y z u v w) X Y = D*n)
    (hC : IsCoprime D (3*polar x y z u v w)) (hY : IsCoprime D Y) :
    ∃ d e : ℤ, D=d*e ∧ IsCoprime d e ∧
      IsSumOfThreeCubes (d^3*n) ∧ IsSumOfThreeCubes (e^3*n) := by
  obtain ⟨d,e,hde,hco,hd,he⟩ := factor hn hC hY
  exact ⟨d,e,hde,hco,h.clear hD ((rotate₁ ..).trans hn) hde he,
    h.clear hD ((rotate₂ ..).trans hn) (hde.trans (mul_comm d e)) (dvd_neg.mpr hd)⟩

theorem Pair.descend (h : Pair D x y z u v w) (hD : D≠0)
    (hn : L D (F x y z) (3*polar x y z u v w) X Y = D*n)
    (hC : IsCoprime D (3*polar x y z u v w)) (hY : IsCoprime D Y) :
    ∃ d : ℤ, d ∣ D ∧ d^2 ≤ |D| ∧ IsSumOfThreeCubes (d^3*n) := by
  obtain ⟨d,e,hde,_,hd,he⟩ := h.contract hD hn hC hY
  rw [hde,abs_mul]
  rcases le_total |d| |e| with hle|hle
  · refine ⟨d,dvd_mul_right _ _,?_,hd⟩
    simpa [← sq] using mul_le_mul_of_nonneg_left hle (abs_nonneg d)
  · refine ⟨e,dvd_mul_left _ _,?_,he⟩
    simpa [← sq] using mul_le_mul_of_nonneg_right hle (abs_nonneg e)

theorem Pair.solve_prime_power {p : ℤ} {m : ℕ} (hp : Prime p) (hD : D=p^m)
    (h : Pair D x y z u v w)
    (hn : L D (F x y z) (3*polar x y z u v w) X Y = D*n)
    (hC : IsCoprime D (3*polar x y z u v w)) (hY : IsCoprime p Y) :
    IsSumOfThreeCubes n := by
  subst D
  have h0 := pow_ne_zero m hp.ne_zero
  have ht := divides hn hC hY.pow_left
  have hunit : p^m=1*p^m := (one_mul _).symm
  by_cases hx : p ∣ X
  · have hny : ¬ p ∣ X-Y := fun hy =>
      (hp.coprime_iff_not_dvd.mp hY) (by simpa using dvd_sub hx hy)
    have hs := (hp.coprime_iff_not_dvd.mpr hny).pow_left.dvd_of_dvd_mul_right ht
    simpa using h.clear h0 ((rotate₂ ..).trans hn) hunit (dvd_neg.mpr hs)
  · have hs := (hp.coprime_iff_not_dvd.mpr hx).pow_left.dvd_of_dvd_mul_left ht
    simpa using h.clear h0 ((rotate₁ ..).trans hn) hunit hs

#print axioms radial
#print axioms Pair.eval
#print axioms Pair.level
#print axioms Pair.clear
#print axioms rotate₁
#print axioms rotate₂
#print axioms divides
#print axioms factor
#print axioms Pair.contract
#print axioms Pair.descend
#print axioms Pair.solve_prime_power

end ThreeCubesResearch.ID.Cyclic
