import Dec30NXFraction

/-! Transport a fixed seed modulo m through a denominator B congruent to one. -/

namespace ThreeCubesResearch.NX
open MarkedShift Dec27GE GUCone.Approx

set_option maxHeartbeats 2000000

namespace SplitShift
variable {x₀ n g B P t a v A J m b l d : ℤ}

private theorem quotient_mod (h : x₀ ≡ g*l [ZMOD g*m]) :
    ∃ v : ℤ, x₀ = g*v ∧ v ≡ l [ZMOD m] := by
  obtain ⟨u,hu⟩ := h.dvd
  exact ⟨l-m*u,by linear_combination -hu,Int.modEq_iff_dvd.mpr ⟨u,by ring⟩⟩

theorem seed_coefficients (h : Seed n m g b l d)
    (hB : B ≡ 1 [ZMOD 3*g*m])
    (ht : t ≡ b [ZMOD 3*g*m])
    (hP : P ≡ b^2+3*g*d [ZMOD 3*g*m]) :
    ∃ a v : ℤ, n = t^3+g*v ∧ P = B^3*t^2+3*g*a ∧
      v^2 ≡ 4*g+9*a^2*t^2 [ZMOD m] := by
  have co : P-B^3*t^2 ≡ 3*g*d [ZMOD 3*g*m] := by
    convert hP.sub ((hB.pow 3).mul (ht.pow 2)) using 1
    ring
  have lv : n-t^3 ≡ g*l [ZMOD g*m] := by
    have j := (ht.of_dvd (show g*m ∣ 3*g*m from ⟨3,by ring⟩)).pow 3
    rw [h.1]
    convert (Int.ModEq.refl (b^3+g*l)).sub j using 1
    ring
  obtain ⟨a,ha,da⟩ := quotient_mod co
  obtain ⟨v,hv,vl⟩ := quotient_mod lv
  have tb := ht.of_dvd (dvd_mul_left _ _)
  exact ⟨a,v,by omega,by omega,(vl.pow 2).trans <| h.2.trans <|
    ((((da.pow 2).mul_left 9).mul (tb.pow 2)).add_left (4*g)).symm⟩

theorem seed_displacement (h : SplitShift n g B P t a v A J)
    (hB : B ≡ 1 [ZMOD m])
    (hv : v^2 ≡ 4*g+9*a^2*t^2 [ZMOD m]) : m ∣ J := by
  have ej : B^2*J ≡ J [ZMOD m] := by simpa using (hB.pow 2).mul_right J
  have eg : B^6*v^2 ≡ 4*g+9*a^2*t^2 [ZMOD m] := by simpa using (hB.pow 6).mul hv
  rw [h.displacement] at ej
  have h0 : B^6*v^2-9*a^2*t^2-4*g ≡ 0 [ZMOD m] := by
    convert (eg.sub_right (9*a^2*t^2)).sub_right (4*g) using 1
    ring
  simpa using (h0.symm.trans ej).dvd

#print axioms seed_coefficients
#print axioms seed_displacement
end SplitShift

end ThreeCubesResearch.NX
