import Dec27TraceTwist

/-! The fourth intersection of a parabola with the isogenous twist. -/
namespace ThreeCubesResearch.CoordTrace

open Polynomial

section
variable {K : Type*} [Field K]

noncomputable def cubic (s t u : K) : K[X] := X^3-C s*X^2+C t*X-C u
noncomputable def intersect (a b c d : K) : K[X] :=
  (C a*X^2+C b*X+C c)^2-X^3-C (d^2)

def bottom (a b s : K) : K := 2*a*b-1+a^2*s

theorem cubic_deg (s t u : K) : (cubic s t u).natDegree=3 := by
  unfold cubic
  compute_degree!

theorem division (a b c d s t u : K) :
    intersect a b c d =
    cubic s t u * (C (a^2)*X + C (bottom a b s)) +
    (C (b^2+2*a*c+s*bottom a b s-t*a^2)*X^2 +
    C (2*b*c+u*a^2-t*bottom a b s)*X +
    C (c^2-d^2+u*bottom a b s)) := by
  unfold intersect cubic bottom
  simp only [map_pow,map_add,map_mul,map_ofNat,map_one,map_sub]
  ring

theorem clean {a b c d s t u : K} (h : cubic s t u ∣ intersect a b c d) :
    intersect a b c d = cubic s t u*(C (a^2)*X+C (bottom a b s)) ∧
    b^2+2*a*c+s*bottom a b s-t*a^2=0 ∧
    2*b*c+u*a^2-t*bottom a b s=0 ∧
    c^2-d^2+u*bottom a b s=0 := by
  let r := b^2+2*a*c+s*bottom a b s-t*a^2
  let q := 2*b*c+u*a^2-t*bottom a b s
  let p := c^2-d^2+u*bottom a b s
  let rem := C r*X^2+C q*X+C p
  have he : rem=0 := by
    by_contra hn
    have hd : cubic s t u ∣ rem := by
      rw [division] at h
      exact (dvd_add_right (dvd_mul_right _ _)).mp h
    have hm := natDegree_le_of_dvd hd hn
    rw [cubic_deg] at hm
    have hl : rem.natDegree≤2 := by unfold rem; compute_degree!
    omega
  have eq := division a b c d s t u
  refine ⟨eq.trans (show _ + rem = _ from by rw [he,add_zero]),?_,?_,?_⟩
  · change r=0
    simpa [rem,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
      using congrArg (fun f : K[X] => f.coeff 2) he
  · change q=0
    simpa [rem,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
      using congrArg (fun f : K[X] => f.coeff 1) he
  · change p=0
    simpa [rem,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
      using congrArg (fun f : K[X] => f.coeff 0) he

theorem fourth {a b c d s t u : K} (h : cubic s t u ∣ intersect a b c d)
    (ha : a≠0) :
    let r := -bottom a b s/a^2
    (a*r^2+b*r+c)^2=r^3+d^2 := by
  intro r
  have hz : a^2*r+bottom a b s=0 := by
    unfold r
    field_simp
    ring
  have he := congrArg (eval r) (clean h).1
  simp only [intersect,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C,hz,mul_zero] at he
  linear_combination he

end

theorem bottom_zero {n : ℤ} (hn : 3∣n) (h9 : ¬9∣n)
    {a b c s t u : RatFunc ℚ}
    (h : cubic s t u ∣ intersect a b c (4*baseD n)) (ha : a≠0) :
    bottom a b s=0 := by
  have e := fourth h ha
  dsimp only at e
  rw [show (4*baseD n)^2=16*(baseD n)^2 by ring] at e
  have h0 := (only_torsion hn h9 e).1
  exact neg_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 2 ha))

#print axioms bottom_zero
end ThreeCubesResearch.CoordTrace
