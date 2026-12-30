import Dec30NXRadical

/-! Paired roots of the cube and the negative coefficient over a common modulus. -/

namespace ThreeCubesResearch.NX
open MarkedShift Dec27GE GUCone.Approx

set_option maxHeartbeats 2000000

namespace SplitShift
variable {n g B s u i k : ℤ}

def rel (n g s : ℤ) := s^3-3*s*g-n
def co (g s : ℤ) := 3*s^2-g
def disc (n g : ℤ) := 27*n^2-64*g^3
def norm (n g s : ℤ) := (rel n g s)^2 + g*(co g s)^2

private theorem invert_co (hs : B ∣ norm n g s)
    (h : IsCoprime B (disc n g)) : IsCoprime B (co g s) := by
  let a := -9*(3*n-8*g*s)
  let b := 3*s*(3*n-8*g*s)+64*g^2
  have e : disc n g = a*rel n g s + b*co g s := by
    unfold a b rel co disc
    ring
  let w := 2*a*b*rel n g s+(b^2-g*a^2)*co g s
  have p : co g s*w ≡ (disc n g)^2 [ZMOD B] := by
    apply Int.modEq_iff_dvd.mpr
    rw [e,show (a*rel n g s+b*co g s)^2-co g s*w = a^2*norm n g s by
      unfold w norm; ring]
    exact dvd_mul_of_dvd_right hs _
  exact (coprime_mod p h.pow_right).of_mul_right_left

private theorem lift_square (h : i^2 ≡ -g [ZMOD B])
    (hg : IsCoprime B g) (h₂ : IsCoprime B 2) :
    ∃ r : ℤ, r ≡ i [ZMOD B] ∧ r^2 ≡ -g [ZMOD B^2] := by
  have hh : IsCoprime B i :=
    by
      have j : IsCoprime B (i*i) := by simpa only [sq] using coprime_mod h hg.neg_right
      exact j.of_mul_right_left
  obtain ⟨w,hw⟩ := h.dvd
  obtain ⟨y,k,hy⟩ := solve_linear (h₂.mul_right hh) w
  exact ⟨i+B*y,Int.modEq_iff_dvd.mpr ⟨-y,by ring⟩,
    Int.modEq_iff_dvd.mpr ⟨k-y^2,by linear_combination hw + B*hy⟩⟩

theorem paired_roots (hs : B ∣ norm n g s) (h : IsCoprime B (disc n g))
    (hg : IsCoprime B g) (h₂ : IsCoprime B 2) :
    ∃ i u : ℤ, i^2 ≡ -g [ZMOD B^2] ∧ u^3 ≡ n [ZMOD B] := by
  have he := invert_co hs h
  obtain ⟨r,hr⟩ := solve_linear he (rel n g s)
  have er : r*co g s ≡ rel n g s [ZMOD B] := Int.modEq_iff_dvd.mpr hr
  have sq : r^2 ≡ -g [ZMOD B] := by
    apply cancel (c:=(co g s)^2) he.pow_right
    rw [show (co g s)^2*r^2 = (r*co g s)^2 by ring]
    exact (er.pow 2).trans <| Int.modEq_iff_dvd.mpr <| by
      rw [show (co g s)^2*(-g)-(rel n g s)^2 = -norm n g s by unfold norm; ring]
      exact dvd_neg.mpr hs
  obtain ⟨i,_,hi⟩ := lift_square sq hg h₂
  refine ⟨i,s-r,hi,Int.modEq_iff_dvd.mpr ?_⟩
  rw [show n-(s-r)^3 = - (rel n g s-r*co g s) + (3*s-r)*(-g-r^2) by
    unfold co rel; ring]
  exact dvd_add (dvd_neg.mpr hr) (dvd_mul_of_dvd_right sq.dvd _)

#print axioms paired_roots
end SplitShift

end ThreeCubesResearch.NX
