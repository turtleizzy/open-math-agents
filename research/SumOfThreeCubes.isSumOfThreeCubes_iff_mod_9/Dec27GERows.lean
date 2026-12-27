import Dec26AnalyticFullList
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Order.Ring.Basic

/-! Arithmetic for two constructions of rows close to a square. -/
namespace ThreeCubesResearch.Dec27GE

open Dec26AnalyticFullList

variable {a b d l n x x₀ y₀ M v : ℤ}

def Row (n x d v : ℤ) : Prop :=
  v ≡ d^2 [ZMOD 4] ∧ 3*d*v = 4*(n-x^3)-d^3

theorem row_square (hr : Row n x d v) {u : ℤ} (hu : v = u^2) :
    ∃ y z : ℤ, y+z = d ∧ x^3+y^3+z^3 = n :=
  (integer_pair_iff_square x d n).mpr ⟨v,u,hu,hr⟩

/-- In a prescribed progression of the rounded coordinate, the displacement
is always a multiple of the marked modulus. -/
theorem progression_row (hd : d ∣ n-x^3) (hc : IsCoprime d (3*M))
    (hy : n ≡ x^3 + y₀^3 + (d-y₀)^3 [ZMOD 3*M]) :
    ∃ v : ℤ, Row n x d v ∧ ∀ y : ℤ, y₀ ≡ y [ZMOD M] →
      ∃ j : ℤ, M ∣ j ∧ v + 4*j = (2*y-d)^2 ∧
        x^3 + y^3 + (d-y)^3 = n + 3*d*j := by
  have hd' : d ∣ x^3 + y₀^3 + (d-y₀)^3 - n := by
    obtain ⟨s,hs⟩ := hd
    exact ⟨d^2-3*d*y₀+3*y₀^2-s, by linear_combination -hs⟩
  obtain ⟨t,ht⟩ := hc.mul_dvd hd' hy.dvd
  refine ⟨(2*y₀-d)^2 - 4*M*t, ⟨?_, ?_⟩, ?_⟩
  · exact Int.modEq_iff_dvd.mpr ⟨d*y₀-y₀^2+M*t, by ring⟩
  · linear_combination 4*ht
  · intro y hey
    obtain ⟨q,hq⟩ := hey.dvd
    rw [show y = y₀ + M*q by omega]
    let s := t + (2*y₀-d)*q + M*q^2
    exact ⟨M*s, dvd_mul_right _ _, by unfold s; ring, by unfold s; linear_combination ht⟩

/-- The binary norm gives an integral coordinate with the cubic divisibility. -/
theorem binary_norm (hd : d = a^3 - n*b^3) (hi : b ∣ l*a^2 - 1) :
    IsCoprime d b ∧ ∃ x : ℤ, b*x = a-l*d ∧ d ∣ n-x^3 := by
  obtain ⟨t,ht⟩ := hi
  have hc : IsCoprime d b := by
    refine ⟨l^2*a, l^2*a*n*b^2-2*t-b*t^2, ?_⟩
    linear_combination l^2*a*hd + (l*a^2+1+b*t)*ht
  let x := l*n*b^2-t*a
  have hx : b*x = a-l*d := by
    unfold x
    linear_combination l*hd + a*ht
  refine ⟨hc, x, hx, hc.pow_right.dvd_of_dvd_mul_left (y := b^3) ?_⟩
  refine ⟨-1 + l*(a^2+a*(b*x)+(b*x)^2), ?_⟩
  linear_combination hd - (a^2+a*(b*x)+(b*x)^2)*hx

/-- A local mark on the input passes to all the rows. -/
theorem binary_row (hd : d = a^3 - n*b^3) (hi : b ∣ l*a^2 - 1)
    (hb : IsCoprime (3*M) b) (hc : IsCoprime d (3*M))
    (hm : b*x₀ ≡ a-l*d [ZMOD 3*M])
    (hy : n ≡ x₀^3 + y₀^3 + (d-y₀)^3 [ZMOD 3*M]) :
    ∃ x v : ℤ, b*x = a-l*d ∧ x₀ ≡ x [ZMOD 3*M] ∧ Row n x d v ∧
      ∀ y : ℤ, y₀ ≡ y [ZMOD M] → ∃ j : ℤ, M ∣ j ∧
        v + 4*j = (2*y-d)^2 ∧ x^3 + y^3 + (d-y)^3 = n + 3*d*j := by
  obtain ⟨_,x,hx,hd'⟩ := binary_norm hd hi
  have hxx : x₀ ≡ x [ZMOD 3*M] := by
    apply Int.modEq_iff_dvd.mpr
    apply hb.dvd_of_dvd_mul_left
    rw [mul_sub, hx]
    exact hm.dvd
  have hxy := hy.trans (((hxx.pow 3).add_right (y₀^3)).add_right ((d-y₀)^3))
  obtain ⟨v,hr,hv⟩ := progression_row hd' hc hxy
  exact ⟨x,v,hx,hxx,hr,hv⟩

theorem binary_unique {a' b' l' : ℤ} (hb : b ≠ 0)
    (hd : d = a^3 - n*b^3) (hd' : d = a'^3 - n*b'^3)
    (hx : b*x = a-l*d) (hx' : b'*x = a'-l'*d)
    (hs : |a*b'-a'*b| < d) : a = a' ∧ b = b' := by
  have he : a*b' = a'*b := by
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_abs_lt_dvd _ hs
    exact ⟨l*b'-l'*b, by linear_combination b*hx' - b'*hx⟩
  have hpos := (abs_nonneg _).trans_lt hs
  have he' : b = b' := by
    apply (show Odd 3 from ⟨1,rfl⟩).pow_injective
    apply mul_left_cancel₀ hpos.ne'
    linear_combination b^3 * hd' - b'^3 * hd - congrArg (fun t : ℤ ↦ t^3) he
  exact ⟨mul_right_cancel₀ hb (by rwa [← he'] at he), he'⟩

/-- The section with b=1. -/
theorem section_square (a n k d w : ℤ) (hd : d = a^3-n)
    (hw : w^2 * 3 = (4*k^3-1)*d^2 - 12*k^2*a*d + 12*k*a^2 - 4)
    (hp : w ≡ d [ZMOD 2]) :
    ∃ x y z : ℤ, x^3+y^3+z^3 = n := by
  obtain ⟨u,hu⟩ := hp.dvd
  refine ⟨a-k*d,w+u,u,?_⟩
  have hy : w+u = d-u := by omega
  rw [hy]
  rw [show w = d-2*u by omega] at hw
  apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
  linear_combination 4*hd * (-1) + d*hw

#print axioms progression_row
#print axioms binary_row
#print axioms binary_unique
#print axioms row_square
#print axioms section_square

end ThreeCubesResearch.Dec27GE
