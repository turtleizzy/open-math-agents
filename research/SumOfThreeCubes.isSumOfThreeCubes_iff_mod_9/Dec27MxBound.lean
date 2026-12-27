import Dec27MxNine
import Dec27TurnInert

/-! A size restriction on any exact zero when the frame determinant
has a simple inert prime factor. -/
namespace ThreeCubesResearch.GUCone.Approx
open Dec26GCMatrix Matrix

variable {n x y z b p : ℤ}

theorem pair_of_frame (hp : Inert p) (hc : IsCoprime p b)
    (e : -(x+y)*(x^2-x*z+z^2)=b*p) :
    p∣x+y ∧ x^2-x*z+z^2∣b := by
  have hd : p∣-(x+y)*(x^2-x*z+z^2) := by rw [e];exact dvd_mul_left _ _
  have pp := Int.prime_iff_natAbs_prime.mpr hp.prime
  have left : p∣x+y := by
    rcases pp.dvd_or_dvd hd with h|h
    · exact (dvd_neg.mp h)
    have d : (p.natAbs:ℤ)∣ReciprocalPlane.Compression.J x (-z) := by
      simpa [ReciprocalPlane.Compression.J,sub_eq_add_neg] using h
    have square_dvd := ReciprocalPlane.Turn.inert_square hp.prime hp.rem d
    have ss : p^2∣x^2-x*z+z^2 := by
      simpa [ReciprocalPlane.Compression.J,sq_abs,sub_eq_add_neg] using square_dvd
    have h2 : p^2∣b*p := e ▸ dvd_mul_of_dvd_right ss (-(x+y))
    rw [sq, mul_comm b] at h2
    exact (hp.nonunit (hc.isUnit_of_dvd ((mul_dvd_mul_iff_left hp.ne).mp h2))).elim
  obtain ⟨d,h⟩ := left
  refine ⟨⟨d,h⟩,-d,?_⟩
  rw [h] at e
  apply mul_left_cancel₀ hp.ne
  linear_combination -e

theorem pair_estimate (e : x^3+y^3+z^3=n) : |x+y|^3≤4*(|n|+|z|^3) := by
  have h : |x+y|^2≤4 * |x^2-x*y+y^2| := by
    rw [sq_abs]
    nlinarith [sq_nonneg (x-y),le_abs_self (x^2-x*y+y^2)]
  have E : (x+y)*(x^2-x*y+y^2)=n-z^3 := by linear_combination e
  have ht := abs_sub n (z^3)
  rw [abs_pow,←E,abs_mul] at ht
  nlinarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (x+y)),ht]

theorem frame_bound (hp : Inert p) (hc : IsCoprime p b) (nb : b≠0)
    (e : -(x+y)*(x^2-x*z+z^2)=b*p) (en : x^3+y^3+z^3=n) :
    |p|^3≤8 * |n| ∨ 3*p^2≤16 * |b| := by
  obtain ⟨hd,hq⟩ := pair_of_frame hp hc e
  have nxy : x+y≠0 := by
    intro h
    apply mul_ne_zero nb hp.ne
    rw [←e,h,neg_zero,zero_mul]
  have hb : x^2-x*z+z^2≤|b| := Int.le_of_dvd (abs_pos.mpr nb) (by simpa using hq)
  have hs : |p|≤|x+y| := Int.le_of_dvd (abs_pos.mpr nxy) ((abs_dvd_abs _ _).mpr hd)
  have hu := (pow_le_pow_left₀ (abs_nonneg p) hs 3).trans (pair_estimate en)
  by_cases h : |p|^3≤8 * |n|
  · exact Or.inl h
  have h2 : |p| < 2 * |z| := by
    by_contra! he
    have hi := pow_le_pow_left₀ (by positivity) he 3
    linarith
  have hi := pow_le_pow_left₀ (abs_nonneg p) h2.le 2
  rw [sq_abs,mul_pow,sq_abs] at hi
  exact Or.inr (by nlinarith [sq_nonneg (2*x-z)])

theorem obstruction {U : Mat} (hp : Inert p) (hc : IsCoprime p b) (nb : b≠0)
    (hf : (frame U).det= -(b*p)) (h : test n 0 U) :
    |p|^3≤8 * |n| ∨ 3*p^2≤16 * |b| := by
  obtain ⟨hn,ht,hq,hx,hy,hz⟩ := h
  have e := orthogonal U ht hq hx hy hz
  rw [e,determinant] at hn
  rw [e,at_triple] at hf
  apply frame_bound hp hc nb _ hn
  rw [neg_mul,hf,neg_neg]

#print axioms obstruction
end ThreeCubesResearch.GUCone.Approx
