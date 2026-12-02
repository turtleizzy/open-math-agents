import BinaryFamilies
import DistinctCenters
import TangentAtInfinity

/-! An irreducible binary cubic with no fixed prime divisor provides a
denominator family for each admissible target without an integral
representation. The final theorem isolates the binary-cubic prime-values
input without adding any axiom to Lean. -/

namespace ThreeCubesResearch.PrimeDenominatorForms

open CubicPath TangentPencil TangentLifts BinaryFamilies DistinctCenters TangentAtInfinity
open Polynomial SumOfThreeCubes

def form (a b c d x y : ℤ) : ℤ := a*x^3+b*x^2*y+c*x*y^2+d*y^3

noncomputable def polynomial (a b c d : ℤ) : ℚ[X] :=
  C (a:ℚ)*X^3+C (b:ℚ)*X^2+C (c:ℚ)*X+C (d:ℚ)

theorem irred_of_nonzero {a b c d : ℤ} (ha : a≠0)
    (h : ∀ x y : ℤ, y≠0 → form a b c d x y≠0) :
    Irreducible (polynomial a b c d) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have ha' : (a:ℚ)≠0 := by exact_mod_cast ha
    have deg : (polynomial a b c d).natDegree=3 := by
      unfold polynomial
      compute_degree!
    rw [deg]; decide
  intro r hr
  have e : (a:ℚ)*r^3+(b:ℚ)*r^2+(c:ℚ)*r+d=0 := by
    simpa [IsRoot,polynomial] using hr
  rw [← r.num_div_den] at e
  have hd : (r.den:ℚ)≠0 := by exact_mod_cast r.den_ne_zero
  field_simp at e
  apply h r.num r.den (by exact_mod_cast r.den_ne_zero)
  unfold form
  exact_mod_cast (show (a:ℚ)*(r.num:ℚ)^3+(b:ℚ)*r.num^2*r.den+
    (c:ℚ)*r.num*r.den^2+(d:ℚ)*r.den^3=0 by linear_combination e)

def HasPrimeForm (n : ℤ) : Prop :=
  ∃ a b c d : ℤ, a≠0 ∧ IsCoprime a d ∧ Irreducible (polynomial a b c d) ∧
    ∀ x y : ℤ, IsSumOfThreeCubes ((form a b c d x y)^3*n)

/-- All four coordinate forms, including the three numerator forms. -/
def HasPrimeFamily (n : ℤ) : Prop :=
  ∃ A B C D : Point ℤ, A 3≠0 ∧ IsCoprime (A 3) (D 3) ∧
    Irreducible (polynomial (A 3) (B 3) (C 3) (D 3)) ∧
    ∀ x y : ℤ, On n (atBinary A B C D x y)

/-- Complete a prescribed first tangent direction to a primitive binary
cubic family, retaining its first denominator value. -/
theorem complete_directions {n g h : ℤ} {P U V A : Point ℤ} (hp : On n P)
    (hd : P 3≠0) (hp0 : P 0≠0) (h01 : P 0^2≠P 1^2) (h02 : P 0^2≠P 2^2)
    (h12 : P 1^2≠P 2^2) (hU : mix n P U=0) (hu3 : U 3=0) (hF : surface n U≠0)
    (hV : mix n P V=0) (hgh : g*h=6) (hA : third n P U=scale g A)
    (hA6 : IsCoprime (A 3) 6) (hUV : IsCoprime (A 3) (third n P V 3)) :
    ∃ B C D : Point ℤ, A 3≠0 ∧ IsCoprime (A 3) (D 3) ∧
      Irreducible (polynomial (A 3) (B 3) (C 3) (D 3)) ∧
      ∀ x y : ℤ, On n (atBinary A B C D x y) := by
  have ha : A 3≠0 := by
    intro e
    have bad : IsCoprime (0:ℤ) 6 := e ▸ hA6
    norm_num [Int.isCoprime_iff_gcd_eq_one] at bad
  obtain ⟨W,hW,hAW,hw⟩ := independent_lift ha hp0 hd hU hu3 hF hV hUV
  obtain ⟨B,C,D,he,hon,hcop⟩ := normalized_tangents hp hU hW hgh hA hA6 hAW
  refine ⟨B,C,D,ha,hcop,irred_of_nonzero ha ?_,hon⟩
  · intro x y hy hz
    apply pencil_nonzero hp hU hW hu3 h01 h02 h12 hw x (6*y) (mul_ne_zero (by decide) hy)
    rw [he]
    change g*form (A 3) (B 3) (C 3) (D 3) x y=0
    rw [hz,mul_zero]

private theorem primitive {n : ℤ} (hNI : ¬IsSumOfThreeCubes n) {P : Point ℤ} (hp : On n P)
    (hd : P 3≠0) (h6 : IsCoprime (P 3) 6) (hc : ∀ i : Fin 3, IsCoprime (P 3) (P i.castSucc))
    (hprim : PrimitiveNumerators P) (h01 : P 0^2≠P 1^2) (h02 : P 0^2≠P 2^2)
    (h12 : P 1^2≠P 2^2) : HasPrimeFamily n := by
  obtain ⟨U,V,A,g,h,hU,hu3,hF,hV,hgh,hA,hA6,hUV⟩ := primitive_directions n P hp hprim h6 hc
  have hp0 : P 0≠0 := by
    intro e
    have h0 : IsCoprime (P 3) (P 0) := hc 0
    exact hNI (of_unit hp (h0.isUnit_of_dvd (e ▸ dvd_zero _)))
  exact ⟨A,complete_directions hp hd hp0 h01 h02 h12 hU hu3 hF hV hgh hA hA6 hUV⟩

private theorem scale_sum {n : ℤ} (s : ℤ) (h : IsSumOfThreeCubes n) :
    IsSumOfThreeCubes (s^3*n) := by
  obtain ⟨x,y,z,he⟩ := h
  exact ⟨s*x,s*y,s*z,by rw [he]; ring⟩

/-- If an admissible target has no integral point, it admits a primitive
irreducible binary cubic denominator form with coprime endpoint values. -/
theorem family_of_admissible {n : ℤ} (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (hNI : ¬IsSumOfThreeCubes n) : HasPrimeFamily n := by
  suffices go : ∀ k : ℕ, ∀ b : ℤ, b.natAbs=k → ¬(b ≡ 4 [ZMOD 9] ∨ b ≡ 5 [ZMOD 9]) →
      ¬IsSumOfThreeCubes b → HasPrimeFamily b from go _ n rfl hn hNI
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro b hb hmod hni
    obtain ⟨P,hp,hd,cop,h01,h02,h12⟩ := exists_center hmod hni (by decide : (6:ℤ)≠0)
    have hc (i : Fin 3) : IsCoprime (P 3) (P i.castSucc) := by
      fin_cases i
      · exact cop.of_mul_right_left.of_mul_right_left.of_mul_right_right
      · exact cop.of_mul_right_left.of_mul_right_right
      · exact cop.of_mul_right_right
    have h6 := cop.of_mul_right_left.of_mul_right_left.of_mul_right_left
    by_cases prim : PrimitiveNumerators P
    · exact primitive hni hp hd h6 hc prim h01 h02 h12
    have hb0 : b≠0 := by rintro rfl; exact hni ⟨0,0,0,by norm_num⟩
    obtain ⟨s,t,he,hs,hm⟩ := smaller_target b P hb0 hp h6 hc prim
    obtain ⟨A,B,C,D,ha,hcop,hirr,repr⟩ :=
      ih _ (hs.trans_eq hb) t rfl hm (fun h => hni (he ▸ scale_sum s h))
    let lift (W : Point ℤ) (i : Fin 4) := if i=3 then W i else s*W i
    refine ⟨lift A,lift B,lift C,lift D,ha,hcop,hirr,fun x y => ?_⟩
    have h := repr x y
    simp only [On,atBinary] at h
    simp [On,atBinary,lift,he]
    linear_combination s^3*h

theorem of_admissible {n : ℤ} (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (hNI : ¬IsSumOfThreeCubes n) : HasPrimeForm n := by
  obtain ⟨A,B,C,D,ha,hcop,hirr,repr⟩ := family_of_admissible hn hNI
  refine ⟨A 3,B 3,C 3,D 3,ha,hcop,hirr,fun x y => ?_⟩
  let Z := atBinary A B C D x y
  refine ⟨Z 0,Z 1,Z 2,?_⟩
  change Z 3^3*n=_
  rw [mul_comm]
  exact (repr x y).symm

/-- Prime values for irreducible integral binary cubic forms having two
coprime endpoint values. This is an explicit hypothesis in the following
implication, and carries no formal assertion that the analytic theorem has
been proved inside this development. -/
def BinaryCubicPrimeValues : Prop :=
  ∀ a b c d : ℤ, a≠0 → IsCoprime a d → Irreducible (polynomial a b c d) →
    ∀ B : ℕ, ∃ (p : ℕ) (x y : ℤ), p.Prime ∧ B<p ∧ form a b c d x y=p

theorem prime_denominators (primeValues : BinaryCubicPrimeValues) {n : ℤ}
    (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B<p ∧ IsSumOfThreeCubes ((p:ℤ)^3*n) := by
  by_cases h : IsSumOfThreeCubes n
  · obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes (B+1)
    exact ⟨p,hp',by omega,scale_sum _ h⟩
  obtain ⟨a,b,c,d,ha,hcop,hirr,repr⟩ := of_admissible hn h
  obtain ⟨p,x,y,hp,hl,he⟩ := primeValues a b c d ha hcop hirr B
  exact ⟨p,hp,hl,he ▸ repr x y⟩

end ThreeCubesResearch.PrimeDenominatorForms
