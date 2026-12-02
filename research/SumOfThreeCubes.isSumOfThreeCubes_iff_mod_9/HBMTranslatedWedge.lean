import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The unit proportionality used to separate the two variables in §5 of
Heath-Brown and Moroz (2004), just after (5.1). This works for composite
moduli, where the nonzero vectors alone would not suffice. -/
namespace ThreeCubesResearch.HBMTranslatedWedge

open scoped BigOperators
variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- Vanishing of every minor of a unimodular row with a second row is exactly
scalar proportionality. Bézout coefficients give the scalar explicitly. -/
theorem scalar_of_minors (x y b : ι → R) (hx : ∑ i,b i*x i=1)
    (hw : ∀ i j, x i*y j=x j*y i) (j : ι) : (∑ i,b i*y i)*x j=y j := by
  calc
    _ = ∑ i,b i*(x j*y i) := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
    _ = ∑ i,b i*(x i*y j) := by simp_rw [←hw]
    _ = (∑ i,b i*x i)*y j := by rw [Finset.sum_mul]; simp [mul_assoc]
    _ = _ := by rw [hx,one_mul]

theorem unit_of_minors (x y b c : ι → R) (hx : ∑ i,b i*x i=1) (hy : ∑ i,c i*y i=1)
    (hw : ∀ i j, x i*y j=x j*y i) :
    ∃! u : Rˣ, ∀ i, (u:R)*x i=y i := by
  let k := ∑ i,b i*y i
  have e : ∀ i,k*x i = y i := scalar_of_minors x y b hx hw
  have inv : k*(∑ i,c i*x i)=1 := by
    rw [←hy,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [←e i]
    ring
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mpr ⟨_,inv⟩
  refine ⟨u,by simpa only [hu] using e,?_⟩
  intro v hv
  apply Units.ext
  rw [hu]
  calc
    (v:R)=(v:R)*(∑ i,b i*x i) := by rw [hx,mul_one]
    _ = ∑ i,b i*y i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [←hv i]
      ring

/-- For primitive integer rows, divisibility of every minor is equivalent
to a unique unit scalar modulo the modulus. -/
theorem modular (n : ℕ) (x y b c : ι → ℤ)
    (hx : ∑ i,b i*x i=1) (hy : ∑ i,c i*y i=1) :
    (∀ i j, (n:ℤ)∣x i*y j-x j*y i) ↔
    ∃! u : (ZMod n)ˣ, ∀ i,(u:ZMod n)*(x i:ZMod n)=y i := by
  constructor
  · intro hw
    apply unit_of_minors (fun i => (x i : ZMod n)) (fun i => (y i : ZMod n))
      (fun i => (b i : ZMod n)) (fun i => (c i : ZMod n))
    · have e : ((∑ i,b i*x i : ℤ) : ZMod n)=1 := by rw [hx]; simp
      push_cast at e
      exact e
    · have e : ((∑ i,c i*y i : ℤ) : ZMod n)=1 := by rw [hy]; simp
      push_cast at e
      exact e
    · intro i j
      have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 (hw i j)
      simpa only [Int.cast_sub,Int.cast_mul,sub_eq_zero] using eq
  · rintro ⟨u,hu,_⟩ i j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1
    simp only [Int.cast_sub,Int.cast_mul]
    rw [←hu i,←hu j]
    ring

#print axioms modular
end ThreeCubesResearch.HBMTranslatedWedge
