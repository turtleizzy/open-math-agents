import Dec27NormSquareMob

/-! Two equations linear in S,z, one square, and a divisibility. -/

namespace ThreeCubesResearch.NormSquare.Mob
open SumOfThreeCubes

section
variable {n S z a b c d m N T A j : ℚ}

theorem Parts.recover (P : Parts n a b c d m N T A j)
    (F : Frame n S z a b c d) (hN : N ≠ 0) :
    let e := (1-m/N)/3
    let D := 3*j^2*delta n S z a b c d/N^2
    scale (T/N) (c*j/N) (-a*j/N) (m/N) e=D ∧
    square (T/N) (A/N) e=D*(S-z) ∧
    third (T/N) (A/N) e (n*b*c*j^2/N^2)=D*z := by
  obtain ⟨h1,h2⟩ := P.values F
  unfold v9 at h1
  unfold s3 at h2
  dsimp only
  refine ⟨?_,?_,?_⟩
  · unfold scale
    apply mul_left_cancel₀ (pow_ne_zero 2 hN)
    field_simp
    linear_combination j*(P.lines F).2.2
  · unfold square
    apply mul_left_cancel₀ (pow_ne_zero 2 hN)
    field_simp
    linear_combination h1
  · unfold third total square
    apply mul_left_cancel₀ (pow_ne_zero 2 hN)
    field_simp
    linear_combination 3*h2-h1

end

variable {n S z a b c d : ℤ}

theorem Frame.cast (h : Frame n S z a b c d) :
    Frame (n:ℚ) S z a b c d := by
  obtain ⟨hl,hr⟩ := h
  unfold f det mark at hl
  unfold g det at hr
  constructor
  · unfold f det mark
    exact_mod_cast hl
  · unfold g det
    exact_mod_cast hr

theorem Frame.solution (h : Frame n S z a b c d) (hN : c^3+n*d^3 ≠ 0)
    (hj : det a b c d ≠ 0) (hd : delta n S z a b c d ≠ 0)
    (hsq : IsSquare (3*delta n S z a b c d*(S-z)))
    (hdiv : S-z ∣ n-z^3) : IsSumOfThreeCubes n := by
  let N := (c:ℚ)^3+n*(d:ℚ)^3
  let m := (a:ℚ)^3+n*(b:ℚ)^3
  let T := (a:ℚ)*(c:ℚ)^2+(n:ℚ)*b*(d:ℚ)^2
  let A := (a:ℚ)^2*c+(n:ℚ)*(b:ℚ)^2*d
  let j := det (a:ℚ) b c d
  let D := delta (n:ℚ) S z a b c d
  have hp : Parts (n:ℚ) a b c d m N T A j := ⟨rfl,rfl,rfl,rfl,rfl⟩
  have hN' : N ≠ 0 := by unfold N; exact_mod_cast hN
  have hj' : j ≠ 0 := by unfold j det; unfold det at hj; exact_mod_cast hj
  have hd' : D ≠ 0 := by
    unfold D delta mark
    unfold delta mark at hd
    exact_mod_cast hd
  obtain ⟨r,hr⟩ := hsq
  have hr' : 3*D*((S:ℚ)-z)=(r:ℚ)*r := by
    unfold D delta mark
    unfold delta mark at hr
    exact_mod_cast hr
  obtain ⟨h1,h2,h3⟩ := hp.recover h.cast hN'
  refine NormSquare.solution (hp.coefficients hN') (e:=(1-m/N)/3)
    (by ring) ?_ ?_ ?_ ?_ hdiv
  · rw [h1]
    change 3*j^2*D/N^2 ≠ 0
    positivity
  · rw [h1]
    exact h3
  · rw [h1,Int.cast_sub]
    exact h2
  · rw [h2]
    refine ⟨j*r/N,?_⟩
    change 3*j^2*D/N^2*((S:ℚ)-z)=_
    field_simp
    linear_combination hr'

#print axioms Frame.solution

end ThreeCubesResearch.NormSquare.Mob
