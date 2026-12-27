import Dec27MxGradient

/-! Open image of the frame coordinate at the finite set of specified primes. -/
namespace ThreeCubesResearch.GUCone.Approx.Fixed

variable {m n D X Y₀ Z : ℤ}

theorem neighborhood (hm : m≠0) (s : Input m n D X Y₀ Z) :
    ∃ L : ℤ, L≠0 ∧ m∣L ∧ Supported m L ∧
      ∀ k : ℤ, D^3*k ≡ K X Y₀ Z [ZMOD L] → Live n k m := by
  let N := D^3*n
  let J := X^2-X*Z+Z^2
  let w := J-Y₀^2
  let k₀ := K X Y₀ Z
  have nj : J≠0 := right_ne_zero_of_mul (show (-(X+Y₀))*J≠0 from s.nonK)
  obtain ⟨d,t,ej,sd,ct⟩ := part m nj
  have nd := left_ne_zero_of_mul (show d*t≠0 by rwa [←ej])
  have ew : w+Y₀^2=d*t := by unfold w;rw [sub_add_cancel,ej]
  obtain ⟨ht,dk,_,ez⟩ := T_of_K s.sum (show K X Y₀ Z=k₀ from rfl)
    (show w=X^2-X*Z+Z^2-Y₀^2 from rfl)
  have dd : d∣w+Y₀^2 := ⟨t,ew⟩
  have dv := dd.trans dk
  have db : d∣w*Y₀+N+k₀ := by rw [←ez];exact dvd_mul_of_dvd_left dd _
  obtain ⟨A,na,sa,r⟩ := grad_part (d*m) s.nonK ht
  let L := A^2*(d*m)
  have nl : L≠0 := mul_ne_zero (pow_ne_zero 2 na) (mul_ne_zero nd hm)
  have dl : d*m∣L := dvd_mul_left _ _
  have ml := (dvd_mul_left _ _).trans dl
  have sl : Supported m L := by
    intro b hb
    have cp := (sd hb).mul_left hb
    exact (sa cp).pow_left.mul_left cp
  refine ⟨L,nl,ml,sl,?_⟩
  intro k e
  have e' := e.of_dvd ((dvd_mul_right _ _).trans dl)
  have dk' := e'.dvd_iff.mpr dv
  have db' := (e'.add_left (w*Y₀+N)).dvd_iff.mpr db
  have aL : A*(d*m)∣L := mul_dvd_mul_right (dvd_pow_self _ (by decide)) _
  have r' := r.change (e.of_dvd aL)
  exact (live nd sd ⟨t,ct,ew⟩ dk' db' (perturb e ht) r').unscale s.unitD

#print axioms neighborhood
end ThreeCubesResearch.GUCone.Approx.Fixed
