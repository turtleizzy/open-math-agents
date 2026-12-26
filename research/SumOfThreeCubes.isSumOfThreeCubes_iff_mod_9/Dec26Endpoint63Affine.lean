import PositivePrimeThreeDivision

/-! The equal-sums surface, its affine chart and its local iteration away from 6. -/
namespace ThreeCubesResearch.Dec26Endpoint63Affine

open ThreeCubesResearch.PositivePrimeThreeDivision

section Chart

variable {K : Type*} [Field K]

def norm (a b : K) := a^2 - a*b + b^2
def left (r s : K) := (r+s)*norm r s-1
def right (r s : K) := (r-2*s)*norm r s-1

theorem composition (r s a b : K) :
    (r*a-s*b)^3+(s*a+(r-s)*b)^3-(a^3+b^3) =
    norm a b * (left r s*a+right r s*b) := by
  unfold left right norm
  ring

/-- Three free parameters yield the two affine points on their common plane cubic. -/
theorem chart (r s t : K) :
    let a := right r s*t
    let b := -(left r s*t)
    (r*a-s*b)^3+(s*a+(r-s)*b)^3=a^3+b^3 := by
  dsimp
  apply sub_eq_zero.mp
  rw [composition, show left r s * (right r s*t)+right r s * -(left r s*t)=0 by ring,
    mul_zero]

theorem inverse_coordinates {x y a b : K} (h : norm a b ≠ 0) :
    let r := (a*x-b*x+b*y)/norm a b
    let s := (a*y-b*x)/norm a b
    x = r*a-s*b ∧ y = s*a+(r-s)*b := by
  dsimp
  constructor <;> field_simp <;> unfold norm <;> ring

/-- On this open chart, every point of the equal sums surface is reached. -/
theorem inverse {x y a b : K} (h : norm a b ≠ 0) (e : x^3+y^3=a^3+b^3) :
    let r := (a*x-b*x+b*y)/norm a b
    let s := (a*y-b*x)/norm a b
    right r s ≠ 0 →
      ∃ t : K, a=right r s*t ∧ b= -(left r s*t) ∧
          x=r*a-s*b ∧ y=s*a+(r-s)*b := by
  intro r s hr
  obtain ⟨hx,hy⟩ := inverse_coordinates (x:=x) (y:=y) h
  change x=r*a-s*b at hx
  change y=s*a+(r-s)*b at hy
  have lin : left r s*a+right r s*b=0 := by
    apply (mul_eq_zero.mp (show norm a b*(left r s*a+right r s*b)=0 from ?_)).resolve_left h
    rw [←composition,←hx,←hy,e,sub_self]
  refine ⟨a/right r s,?_,?_,hx,hy⟩
  · field_simp
  · field_simp
    linear_combination lin

end Chart

section Iteration

variable {K : Type*} [Field K]

/-- The nontrivial term in the tripling denominator produces a specific cube root. -/
theorem unit_triple {x y : K} (hc : ¬ ∃ z : K, x^3+y^3=z^3) :
    x*y*(x^6+x^3*y^3+y^6) ≠ 0 := by
  have hx : x ≠ 0 := by rintro rfl; exact hc ⟨y,by ring⟩
  have hy : y ≠ 0 := by rintro rfl; exact hc ⟨x,by ring⟩
  refine mul_ne_zero (mul_ne_zero hx hy) ?_
  intro e
  refine hc ⟨-(x^2)/y,?_⟩
  field_simp
  linear_combination e

theorem unit_double {x y : K} (hc : ¬ ∃ z : K, x^3+y^3=2*z^3) :
    x^3-y^3 ≠ 0 := by
  intro e
  exact hc ⟨y, by linear_combination e⟩

noncomputable def twice (P : K × K) : K × K :=
  let u := P.1
  let v := P.2
  (-v*(2*u^3+v^3)/(u^3-v^3),u*(u^3+2*v^3)/(u^3-v^3))

noncomputable def thrice (P : K × K) : K × K :=
  (rawY P.1 P.2/rawD P.1 P.2, rawX P.1 P.2/rawD P.1 P.2)

def On (c : K) (P : K × K) : Prop := P.1^3 + P.2^3 = c

theorem twice_step {c : K} (hc : ¬ ∃ z : K, c=2*z^3)
    (P : K × K) (hP : On c P) :
    P.1^3-P.2^3 ≠ 0 ∧ On c (twice P) := by
  obtain ⟨x,y⟩ := P
  change x^3+y^3=c at hP
  subst c
  have h := unit_double hc
  refine ⟨h,?_⟩
  dsimp [On,twice]
  field_simp
  ring

theorem thrice_step (h3 : (3:K) ≠ 0) {c : K} (hc : ¬ ∃ z : K, c=z^3)
    (P : K × K) (hP : On c P) :
    rawD P.1 P.2 ≠ 0 ∧ On c (thrice P) := by
  obtain ⟨x,y⟩ := P
  change x^3+y^3=c at hP
  subst c
  have h : rawD x y ≠ 0 := by
    rw [rawD, mul_assoc (3:K), mul_assoc (3:K)]
    exact mul_ne_zero h3 (unit_triple hc)
  refine ⟨h,?_⟩
  dsimp [On,thrice]
  field_simp
  linear_combination triple_identity x y

theorem iterate_on (h3 : (3:K) ≠ 0) {c : K} (hc : ¬ ∃ z : K, c=z^3)
    (h2c : ¬ ∃ z : K, c=2*z^3)
    (P : K × K) (hP : On c P) (i j : ℕ) :
    On c ((twice^[i]) ((thrice^[j]) P)) := by
  induction i with
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (twice_step h2c _ ih).2
  | zero =>
    rw [Function.iterate_zero_apply]
    induction j with
    | zero => exact hP
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (thrice_step h3 hc _ ih).2

end Iteration
end ThreeCubesResearch.Dec26Endpoint63Affine

#print axioms ThreeCubesResearch.Dec26Endpoint63Affine.chart
#print axioms ThreeCubesResearch.Dec26Endpoint63Affine.inverse
#print axioms ThreeCubesResearch.Dec26Endpoint63Affine.iterate_on
