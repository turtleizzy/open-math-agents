import CubicPath

/-! A prime companion's six coordinate permutations supply at least two
nonvanishing polars at its own denominator. -/
namespace ThreeCubesResearch.SixPrimeCompanionPermutations
variable {K : Type*} [Field K]

def dots (a b c x y z : K) : Fin 6 → K :=
  ![a*x+b*y+c*z, b*x+c*y+a*z, c*x+a*y+b*z,
    b*x+a*y+c*z, a*x+c*y+b*z, c*x+b*y+a*z]

theorem balanced (a b c x y z : K) :
    let f := dots a b c x y z
    f 0 + f 1 + f 2 = f 3 + f 4 + f 5 := by
  dsimp [dots]
  ring

theorem exists_hit (a b c x y z : K) (hab : a ≠ b) (hs : a+b+c ≠ 0)
    (nonzero : ¬ (x=0 ∧ y=0 ∧ z=0)) : ∃ i, dots a b c x y z i ≠ 0 := by
  by_contra! hn
  have h0 := hn 0
  have h2 := hn 2
  have h3 := hn 3
  have h5 := hn 5
  dsimp [dots] at h0 h2 h3 h5
  have hxy : x = y := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (a-b)*(x-y)=0 by linear_combination h0-h3)).resolve_left (sub_ne_zero.mpr hab))
  have hyz : y = z := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (a-b)*(y-z)=0 by linear_combination h2-h5)).resolve_left (sub_ne_zero.mpr hab))
  subst x
  subst y
  have hz : z = 0 := (mul_eq_zero.mp
    (show (a+b+c)*z=0 by linear_combination h0)).resolve_left hs
  exact nonzero ⟨hz,hz,hz⟩

theorem two_hits (f : Fin 6 → K) (h : f 0 + f 1 + f 2 = f 3 + f 4 + f 5)
    (i : Fin 6) (hi : f i ≠ 0) : ∃ j, j ≠ i ∧ f j ≠ 0 := by
  classical
  by_contra! hn
  fin_cases i
  all_goals
    try have z0 : f 0 = 0 := hn 0 (by decide)
    try have z1 : f 1 = 0 := hn 1 (by decide)
    try have z2 : f 2 = 0 := hn 2 (by decide)
    try have z3 : f 3 = 0 := hn 3 (by decide)
    try have z4 : f 4 = 0 := hn 4 (by decide)
    try have z5 : f 5 = 0 := hn 5 (by decide)
    simp_all only [zero_add, add_zero]
    first | exact hi h | exact hi h.symm | exact hi rfl

theorem two_good_permutations (a b c x y z : K) (hab : a ≠ b) (hs : a+b+c ≠ 0)
    (nonzero : ¬ (x=0 ∧ y=0 ∧ z=0)) :
    ∃ i j, i ≠ j ∧ dots a b c x y z i ≠ 0 ∧ dots a b c x y z j ≠ 0 := by
  obtain ⟨i,hi⟩ := exists_hit a b c x y z hab hs nonzero
  obtain ⟨j,hji,hj⟩ := two_hits _ (balanced a b c x y z) i hi
  exact ⟨i,j,hji.symm,hi,hj⟩

#print axioms two_good_permutations
end ThreeCubesResearch.SixPrimeCompanionPermutations
