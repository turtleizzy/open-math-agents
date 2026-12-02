import CubicCancellation
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.KummerPolynomial

/-! The roots of a pair-sum polynomial on a cubic surface have a fixed
cube root of the target in their residue algebra. The norm records the
corresponding degree restriction even for reducible pair sums. -/

namespace ThreeCubesResearch.PairSumFields

open Polynomial SumOfThreeCubes

theorem no_rational_cube {n : ℤ} (hn : ¬IsSumOfThreeCubes n) (t : ℚ) : t^3≠n := by
  intro h
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (K:=ℚ) (R:=ℤ)
    (by decide : 0<3) (show IsIntegral ℤ (t^3) by rw [h]; exact isIntegral_algebraMap)
  change (a:ℚ)=t at ha
  rw [← ha] at h
  exact hn ⟨a,0,0,by simpa using (show n=a^3 by exact_mod_cast h.symm)⟩

private theorem multiple {n q : ℚ} (hn : ∀ t : ℚ, t^3≠n) (k : ℕ) (h : q^3=n^k) :
    3 ∣ k := by
  have hn0 : n≠0 := by rintro rfl; exact hn 0 (by norm_num)
  have hq0 : q≠0 := by intro e; exact pow_ne_zero k hn0 (by simpa [e] using h.symm)
  have hx := Nat.mod_add_div k 3
  have hne : n^(k/3)≠0 := pow_ne_zero _ hn0
  have eqn : (q/n^(k/3))^3=n^(k%3) := by
    field_simp
    rw [h,← pow_mul,← pow_add]
    congr 1; omega
  have hm := Nat.mod_lt k (by decide : 0<3)
  by_contra hbad
  have hz : k%3≠0 := fun e => hbad (Nat.dvd_of_mod_eq_zero e)
  rcases (show k%3=1 ∨ k%3=2 by omega) with h1 | h2
  · exact hn _ (by simpa [h1] using eqn)
  · let u := q/n^(k/3)
    have hu : u^3=n^2 := by simpa [u,h2] using eqn
    have hu0 : u≠0 := div_ne_zero hq0 hne
    apply hn (n/u)
    rw [div_pow,div_eq_iff (pow_ne_zero _ hu0),hu]; ring

/-- This holds for any polynomial divisor coprime to the denominator and
includes every one of its prime powers. -/
theorem divisor_degree {n : ℚ} (hn : ∀ t : ℚ, t^3≠n) {f z d : ℚ[X]}
    (hc : IsCoprime f d) (hf : f ∣ z^3-C n*d^3) : 3 ∣ f.natDegree := by
  let φ := AdjoinRoot.mk f
  let norm := Algebra.norm ℚ (S:=AdjoinRoot f)
  have deg : Module.finrank ℚ (AdjoinRoot f)=f.natDegree := finrank_quotient_span_eq_natDegree
  have eqn : φ z^3=algebraMap ℚ (AdjoinRoot f) n*(φ d)^3 := by
    have e := (AdjoinRoot.mk_eq_zero (f:=f)).2 hf
    simpa only [φ,AdjoinRoot.algebraMap_eq,map_sub,map_pow,map_mul,AdjoinRoot.mk_C,sub_eq_zero] using e
  obtain ⟨a,b,hab⟩ := hc
  have ub : φ b*φ d=1 := by
    have e := congrArg φ hab
    simpa only [φ,map_add,map_mul,AdjoinRoot.mk_self,mul_zero,zero_add,map_one] using e
  have nd : norm (φ d)≠0 := by
    have e := congrArg norm ub
    rw [map_mul,map_one] at e
    intro w; simp [w] at e
  apply multiple hn (q:=norm (φ z)/norm (φ d))
  rw [div_pow,div_eq_iff (pow_ne_zero _ nd)]
  have he := congrArg norm eqn
  simpa only [norm,map_mul,map_pow,Algebra.norm_algebraMap,deg] using he

theorem pair_degree {n : ℚ} (hn : ∀ t : ℚ, t^3≠n) {a b c d f : ℚ[X]}
    (eqn : a^3+b^3+c^3=C n*d^3) (hf : f ∣ a+b) (hc : IsCoprime f d) : 3 ∣ f.natDegree := by
  apply divisor_degree hn hc (z:=c)
  exact hf.trans ⟨-(a^2-a*b+b^2),by linear_combination eqn⟩

/-- A degree-three pair sum with no common zero with the denominator is
irreducible and defines the pure cubic field of the target. -/
theorem pair_field {n : ℚ} (hn : ∀ t : ℚ, t^3≠n) {a b c d : ℚ[X]}
    (eqn : a^3+b^3+c^3=C n*d^3) (hc : IsCoprime d c) (hg : (a+b).natDegree=3) :
    Irreducible (a+b) ∧ Nonempty (AdjoinRoot (X^3-C n) ≃ₐ[ℚ] AdjoinRoot (a+b)) := by
  let g := a+b
  have rel : g ∣ c^3-C n*d^3 := ⟨-(a^2-a*b+b^2),by dsimp [g]; linear_combination eqn⟩
  have cop : IsCoprime g d := by
    obtain ⟨r,s,e⟩ := hc.pow_right (n:=3)
    exact ⟨-s*(a^2-a*b+b^2),r+s*C n*d^2,by dsimp [g]; linear_combination e-s*eqn⟩
  have hi : Irreducible g := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [hg]; decide
    intro t ht
    have hdiv : X-C t ∣ g := dvd_iff_isRoot.2 ht
    obtain ⟨k,hk⟩ := hdiv
    have h := pair_degree hn eqn (show X-C t ∣ a+b from ⟨k,hk⟩)
      (show IsCoprime (X-C t) d from (hk ▸ cop : IsCoprime ((X-C t)*k) d).of_mul_left_left)
    simp at h
  let H : ℚ[X] := X^3-C n
  have hH : Irreducible H := X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 3) hn
  have : Fact (Irreducible g) := ⟨hi⟩
  have : Fact (Irreducible H) := ⟨hH⟩
  let φ := AdjoinRoot.mk g
  have hD : φ d≠0 := by
    intro e
    exact hi.not_isUnit (cop.isRelPrime.isUnit_of_dvd (AdjoinRoot.mk_eq_zero.mp e))
  let w := φ c / φ d
  have hw : w^3=algebraMap ℚ (AdjoinRoot g) n := by
    dsimp only [w]
    rw [div_pow,div_eq_iff (pow_ne_zero _ hD)]
    rw [show algebraMap ℚ (AdjoinRoot g)=AdjoinRoot.of g from Subsingleton.elim _ _]
    simpa only [φ,map_sub,map_pow,map_mul,AdjoinRoot.mk_C,sub_eq_zero]
      using (AdjoinRoot.mk_eq_zero (f:=g)).2 rel
  let ι := Algebra.ofId ℚ (AdjoinRoot g)
  have root : H.eval₂ ι.toRingHom w=0 := by
    simpa [H,ι] using sub_eq_zero.mpr hw
  let f := AdjoinRoot.liftAlgHom H ι w root
  have : FiniteDimensional ℚ (AdjoinRoot H) := (AdjoinRoot.powerBasis hH.ne_zero).finite
  have : FiniteDimensional ℚ (AdjoinRoot g) := (AdjoinRoot.powerBasis hi.ne_zero).finite
  have hdim : Module.finrank ℚ (AdjoinRoot H)=Module.finrank ℚ (AdjoinRoot g) := by
    change Module.finrank ℚ (_ ⧸ Ideal.span {H})=Module.finrank ℚ (_ ⧸ Ideal.span {g})
    rw [finrank_quotient_span_eq_natDegree,finrank_quotient_span_eq_natDegree,hg]
    dsimp [H]; compute_degree!
  exact ⟨hi,⟨AlgEquiv.ofBijective f ⟨f.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=f.toLinearMap) hdim).1 f.injective⟩⟩⟩

open CubicPath TangentPencil CubicCancellation PrimeDenominatorForms

def PurePair (n : ℤ) (f : ℚ[X]) : Prop :=
  f.natDegree=3 ∧ Irreducible f ∧ Nonempty (AdjoinRoot (X^3-C (n:ℚ)) ≃ₐ[ℚ] AdjoinRoot f)

/-- All three pair sums in one family give models of the same pure cubic
field, even though the denominator polynomial may define a different field. -/
theorem three_fields {n : ℤ} (hm : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (hn : ¬IsSumOfThreeCubes n) :
    ∃ A B C D : Point ℤ, (∀ u v : ℤ, On n (atBinary A B C D u v)) ∧
      let q := coordinates A B C D
      Irreducible (q 3) ∧ PurePair n (q 0+q 1) ∧ PurePair n (q 1+q 2) ∧ PurePair n (q 2+q 0) := by
  obtain ⟨A,B,C,D,ha,hcop,hirr,hon⟩ := family_of_admissible hm hn
  let q := coordinates A B C D
  obtain ⟨he,hc⟩ := coordinate_coprime hn A B C D ha hcop hirr hon
  have eqn : q 0^3+q 1^3+q 2^3=Polynomial.C (n:ℚ)*q 3^3 := he
  have atA : A 0^3+A 1^3+A 2^3=n*A 3^3 := by simpa [On,atBinary] using hon 1 0
  have hd : (A 3:ℚ)≠0 := by exact_mod_cast ha
  have go (i j k : Fin 4) (ac : A i^3+A j^3+A k^3=n*A 3^3)
      (pol : q i^3+q j^3+q k^3=Polynomial.C (n:ℚ)*q 3^3)
      (cop : IsCoprime (q 3) (q k)) : PurePair n (q i+q j) := by
    have hij : A i+A j≠0 := by
      intro h
      apply no_rational_cube hn ((A k:ℚ)/A 3)
      rw [div_pow,div_eq_iff (pow_ne_zero _ hd)]
      exact_mod_cast (show A k^3=n*A 3^3 by linear_combination ac-(A i^2-A i*A j+A j^2)*h)
    have hsum : q i+q j = polynomial (A i+A j) (B i+B j) (C i+C j) (D i+D j) := by
      simp only [q,coordinates,polynomial,Int.cast_add,map_add]; ring
    have deg : (q i+q j).natDegree=3 := by
      rw [hsum]
      have hcoef : ((A i+A j:ℤ):ℚ)≠0 := by exact_mod_cast hij
      unfold polynomial
      compute_degree!
    exact ⟨deg,pair_field (no_rational_cube hn) pol cop deg⟩
  exact ⟨A,B,C,D,hon,hirr,go 0 1 2 atA eqn (hc 2),
    go 1 2 0 (by linear_combination atA) (by linear_combination eqn) (hc 0),
    go 2 0 1 (by linear_combination atA) (by linear_combination eqn) (hc 1)⟩

end ThreeCubesResearch.PairSumFields
