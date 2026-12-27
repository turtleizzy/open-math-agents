import Dec27MxPower

/-! Solving the two linear recovery equations at a prime power. Losing
the supported part of w+y² twice suffices, even at ramified primes. -/
namespace ThreeCubesResearch.GUCone.Approx.Fixed

variable {m d n k w y D A : ℤ}

private theorem divide_d (h : UnitPart m d D) (hs : Supported m d) (ha : d∣A) :
    ∃ x, D*x ≡ A [ZMOD d^2*m] := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,rfl⟩ := ha
  obtain ⟨x,hx⟩ := solve_mul ((hs hu).mul_left hu) v
  exact ⟨x,by rw [sq,mul_assoc,mul_assoc d u x];exact hx.mul_left'⟩

private theorem norm_recover {x z : ℤ} (nd : d≠0) (h : UnitPart m d D)
    (hx : D*x ≡ -A [ZMOD d^2*m]) {B : ℤ} (hz : D*z ≡ B [ZMOD d^2*m])
    (he : D^3 ≡ A^2+A*B+B^2 [ZMOD d^2*m]) :
    x^2-x*z+z^2 ≡ D [ZMOD m] := by
  have e : D^2*(x^2-x*z+z^2) ≡ D^2*D [ZMOD d^2*m] := by
    refine (from_eq ?_).trans ((((hx.pow 2).sub (hx.mul hz)).add (hz.pow 2)).trans ?_)
    · ring
    refine (from_eq ?_).trans (he.symm.trans (from_eq ?_)) <;> ring
  obtain ⟨u,hu,rfl⟩ := h
  rw [mul_pow,mul_assoc,mul_assoc (d^2) (u^2) (d*u)] at e
  exact cancel hu.pow_right (Int.ModEq.mul_left_cancel' (pow_ne_zero 2 nd) e)

theorem decode (nd : d≠0) (h : UnitPart m d (w+y^2)) (hs : Supported m d)
    (hk : d∣k) (hb : d∣w*y+n+k) (ht : d^2*m∣T n k w y) :
    ∃ x z : ℤ, Near n k m x y z := by
  let D := w+y^2
  have hd : d∣D := by obtain ⟨u,_,e⟩ := h;exact ⟨u,e⟩
  obtain ⟨x,hx⟩ := divide_d h hs (dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right hd y) hk))
  obtain ⟨z,hz⟩ := divide_d h hs hb
  rw [T_eq] at ht
  have he := norm_recover nd h hx hz (Int.modEq_iff_dvd.mpr ht).symm
  have ex := hx.of_dvd (dvd_mul_left m (d^2))
  have ez := hz.of_dvd (dvd_mul_left m (d^2))
  refine ⟨x,z,?_,?_⟩
  · refine (from_eq ?_).trans (((he.mul_right (x+z)).add_right (y^3)).trans ?_)
    · ring
    rw [mul_add]
    refine ((ex.add ez).add_right _).trans (from_eq ?_)
    ring
  unfold K
  refine (he.mul_left _).trans ?_
  rw [show -(x+y)*(w+y^2)= -((w+y^2)*x)-y*(w+y^2) by ring]
  refine (ex.neg.sub_right _).trans (from_eq ?_)
  ring

#print axioms decode
end ThreeCubesResearch.GUCone.Approx.Fixed
