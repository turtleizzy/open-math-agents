import Dec30IXHallWindow

/-! Integrality at two and three, and realization of the congruences. -/
namespace ThreeCubesResearch.IX.Hall

set_option maxHeartbeats 1000000

variable {n b w t : ℤ} {k : ℕ}

private theorem p3 (ht : t ≡ -1 [ZMOD 3]) : 9 ∣ P t ∧ 3 ∣ Q t := by
  refine ⟨?_,(modQ ht).dvd_iff.mpr (by decide)⟩
  rcases show t ≡ 2 [ZMOD 9] ∨ t ≡ 5 [ZMOD 9] ∨ t ≡ 8 [ZMOD 9] by
    unfold Int.ModEq at *; omega with h|h|h <;>
    exact (modP h).dvd_iff.mpr (by decide)

private theorem p2 (t : ℤ) : P t ≡ 1 [ZMOD 2] ∧ f t ≡ -1 [ZMOD 4] := by
  constructor
  · rcases show t ≡ 0 [ZMOD 2] ∨ t ≡ 1 [ZMOD 2] by
      unfold Int.ModEq; omega with h|h <;>
      exact (modP h).trans (by decide)
  · rcases show t ≡ 0 [ZMOD 4] ∨ t ≡ 1 [ZMOD 4] ∨ t ≡ 2 [ZMOD 4] ∨ t ≡ 3 [ZMOD 4] by
      unfold Int.ModEq; omega with h|h|h|h <;>
      exact (modf h).trans (by decide)

private theorem sixth (h : b ≡ 1 [ZMOD 6]) : b^6 ≡ 1 [ZMOD 4] := by
  rcases show b ≡ 1 [ZMOD 4] ∨ b ≡ 3 [ZMOD 4] by
    unfold Int.ModEq at *; omega with e|e <;>
    exact (e.pow 6).trans (by decide)

private theorem single (h : b ≡ 1 [ZMOD 6]) : b ≡ 1 [ZMOD 2] :=
  h.of_dvd (by decide : (2:ℤ) ∣ 6)

theorem Input.numerator (d : Input n b w t k) :
    4*(3*3^k)*w^2 ∣ w^6+b^6*f t-4*n := by
  have c := coprime3 d.w1
  have t1 : IsCoprime 4 (3:ℤ) := ⟨1,-1,by decide⟩
  have t2 : IsCoprime 4 ((3:ℤ)*3^k) := t1.mul_right t1.pow_right
  have t3 : IsCoprime (w^2) (4*(3*3^k)) :=
    ((coprime4 d.w1).mul_right (c.mul_right c.pow_right)).pow_left
  apply t3.symm.mul_dvd
  · apply t2.mul_dvd
    · have e := ((sixth d.w1).add ((sixth d.b1).mul (p2 t).2)).sub_right (4*n)
      exact e.dvd_iff.mpr ⟨-n,by ring⟩
    · have e := ((modf d.t1).mul_left (b^6)).add_left (w^6)
      apply (e.sub_right (4*n)).dvd_iff.mpr
      rw [show w^6+b^6*f (-1)-4*n = w^6 - 13*b^6 - 4*n by unfold f; ring]
      exact d.padic
  · rw [show w^6+b^6*f t-4*n = w^2*w^4 + (b^6*f t-4*n) by ring]
    exact dvd_add (dvd_mul_right _ _) d.shift.dvd

structure Row (n b w t x H j : ℤ) : Prop where
  third : 3*x = -b^2 * Q t
  diff : 9*w*H = b^3 * P t
  shift : 12*w^2*j = w^6 + b^6*f t - 4*n
  odd : H ≡ 1 [ZMOD 2]

theorem Input.realize (d : Input n b w t k) :
    ∃ x H j : ℤ, Row n b w t x H j ∧ 3^k ∣ j := by
  obtain ⟨hp,hq⟩ := p3 (d.t1.of_dvd (dvd_mul_right _ _))
  have h9 : IsCoprime 9 w := by
    have c := (coprime3 d.w1).symm
    rw [show (9:ℤ) = 3*3 by decide]
    exact c.mul_left c
  obtain ⟨x,hx⟩ := dvd_mul_of_dvd_right hq (-b^2)
  obtain ⟨H,hH⟩ := dvd_mul_of_dvd_right (h9.mul_dvd hp d.diff) (b^3)
  obtain ⟨z,hz⟩ := d.numerator
  refine ⟨x,H,3^k*z,⟨hx.symm,hH.symm,by rw [hz];ring,?_⟩,dvd_mul_right _ _⟩
  have e : 9*w ≡ 1 [ZMOD 2] :=
    ((single d.w1).mul_left 9).trans (by decide)
  have u : b^3*P t ≡ 1 [ZMOD 2] :=
    (((single d.b1).pow 3).mul (p2 t).1).trans (by decide)
  rw [hH] at u
  have i := (e.mul_right H).symm.trans u
  rwa [one_mul] at i

#print axioms Input.realize

end ThreeCubesResearch.IX.Hall
