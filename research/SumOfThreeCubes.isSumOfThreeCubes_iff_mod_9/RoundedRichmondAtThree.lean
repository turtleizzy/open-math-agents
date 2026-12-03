import PositiveRoundedRichmond

/-! The pair sum on the two-parameter chart has a 3-adic pole on hard targets. -/
namespace ThreeCubesResearch.RoundedRichmondAtThree
open PositiveRoundedRichmond

private lemma case_unit (a g m t i : ZMod 3) (ha : a ≠ 0) :
    let c := 3*g-2*a
    let b := 3*m-6*g^3+6*a*g^2-a^3
    V m g c b ≠ t*D m g c a b*i := by
  revert ha i t m g a
  decide

private lemma case_g (k A g t i : ℤ) (hg : (g:ZMod 3)≠0) :
    let m := 3*k
    let a := 3*A
    let c := 3*g-2*a
    let b := 3*m-6*g^3+6*a*g^2-a^3
    V m g c b ≠ t*D m g c a b*i := by
  let C := g-2*A
  let B := 3*k-2*g^3+6*A*g^2-9*A^3
  change V (3*k) g (3*g-2*(3*A)) _ ≠ t*D (3*k) g (3*g-2*(3*A)) _ _*i
  intro eq
  have e : 27*(3*k)*C^3*g^3-B^3=t*(9*A*C*(B^2+9*(3*k)*C^2*g))*i := by
    dsimp [V,D,H] at eq
    dsimp [C,B]
    apply mul_left_cancel₀ (by norm_num : (27:ℤ)≠0)
    linear_combination eq
  have f := congrArg (Int.castRingHom (ZMod 3)) e
  have bad (g k A t i : ZMod 3) (hg : g≠0) :
      let C := g-2*A
      let B := 3*k-2*g^3+6*A*g^2-9*A^3
      27*(3*k)*C^3*g^3-B^3≠t*(9*A*C*(B^2+9*(3*k)*C^2*g))*i := by
    revert hg i t A k g
    decide
  exact bad g k A t i hg (by simpa [C,B] using f)

private lemma case_k (k A G t i : ℤ) (hk : (k:ZMod 3)≠0) :
    let m := 3*k
    let g := 3*G
    let a := 3*A
    let c := 3*g-2*a
    let b := 3*m-6*g^3+6*a*g^2-a^3
    V m g c b ≠ t*D m g c a b*i := by
  let C := 3*G-2*A
  let B := k-18*G^3+18*A*G^2-3*A^3
  change V (3*k) (3*G) (3*(3*G)-2*(3*A)) _ ≠ t*D (3*k) (3*G) (3*(3*G)-2*(3*A)) _ _*i
  intro eq
  have e : 81*k*C^3*G^3-B^3=t*(3*A*C*(B^2+9*k*C^2*G))*i := by
    dsimp [V,D,H] at eq
    dsimp [C,B]
    apply mul_left_cancel₀ (by norm_num : (729:ℤ)≠0)
    linear_combination eq
  have f := congrArg (Int.castRingHom (ZMod 3)) e
  have bad (G k A t i : ZMod 3) (hk : k≠0) :
      let C := 3*G-2*A
      let B := k-18*G^3+18*A*G^2-3*A^3
      81*k*C^3*G^3-B^3≠t*(3*A*C*(B^2+9*k*C^2*G))*i := by
    revert hk i t A k G
    decide
  exact bad G k A t i hk (by simpa [C,B] using f)

/-- For n=3k with k a 3-unit, the pair-sum numerator V cannot be tD times an integer. -/
theorem pair_sum_pole (k a g t : ℤ) (hk : (k:ZMod 3)≠0)
    (prim : (a:ZMod 3)≠0 ∨ (g:ZMod 3)≠0 ∨ (t:ZMod 3)≠0) (i : ℤ) :
    let m := 3*k*t^3
    let c := 3*g-2*a
    let b := 3*m-6*g^3+6*a*g^2-a^3
    V m g c b ≠ t*D m g c a b*i := by
  dsimp only
  by_cases ha : (a:ZMod 3)=0
  · obtain ⟨A,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp ha
    by_cases hg : (g:ZMod 3)=0
    · have ht := (prim.resolve_left (not_not_intro ha)).resolve_left (not_not_intro hg)
      obtain ⟨G,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd g 3).mp hg
      have hkt : ((k*t^3:ℤ):ZMod 3)≠0 := by simpa using mul_ne_zero hk (pow_ne_zero 3 ht)
      have hh := case_k (k*t^3) A G t i hkt
      norm_num [mul_assoc] at hh ⊢
      exact hh
    · have hh := case_g (k*t^3) A g t i hg
      norm_num [mul_assoc] at hh ⊢
      exact hh
  · intro eq
    have f := congrArg (Int.castRingHom (ZMod 3)) eq
    apply case_unit (a:ZMod 3) g (3*(k:ZMod 3)*(t:ZMod 3)^3) t i ha
    dsimp [V,D,H] at f ⊢
    simpa using f

#print axioms pair_sum_pole
end ThreeCubesResearch.RoundedRichmondAtThree
