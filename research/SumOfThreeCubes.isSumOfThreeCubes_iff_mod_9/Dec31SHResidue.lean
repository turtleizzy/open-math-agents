import Dec31SHFiber

/-! One digit of a quadratic point determines the quadratic component of the gradient and its scalar projections. -/
namespace ThreeCubesResearch.Shared

set_option maxHeartbeats 800000
noncomputable section

variable {p w s k j : ℕ} {a b c d x y z n u v m : ℤ}


open Stride FX.Mesh DyadicCount Finset
open scoped Classical

variable {T : ℕ → Vec} {A B X Y Z V W : Vec} {D R S C K H δ t : ℤ}
  {q m₀ h u₀ r L : ℕ} {I : Finset ℕ}


def Reduces (q : ℕ) (D δ : ℤ) (Y Z X : Vec) :=
  ∃ t : ℤ, (q:ℤ) ∣ t^2-δ ∧ ∀ i, (q:ℤ) ∣ D*X i-Y i-t*Z i

theorem reduces_line (g : (q:ℤ) ∣ t^2-δ) (f : ∀ i, (q:ℤ) ∣ D*X i-Y i-t*Z i) :
    Seven.parallel q (evenPart δ Y Z+t • oddPart Y Z) X := by
  refine ⟨D^2,fun i => ?_⟩
  simp only [Pi.add_apply,evenPart,oddPart,Pi.smul_apply,smul_eq_mul]
  rw [show Y i^2+δ*Z i^2+t*(2*Y i*Z i)-D^2*X i^2 =
    (D*X i-Y i-t*Z i)*(-(D*X i+Y i+t*Z i))+(t^2-δ)*(-Z i^2) by ring]
  exact dvd_add (dvd_mul_of_dvd_left (f i) _) (dvd_mul_of_dvd_left g _)

theorem reduces_dot (f : ∀ i, (q:ℤ) ∣ D*X i-Y i-t*Z i) (V : Vec) :
    (q:ℤ) ∣ D*dot V X-dot V Y-t*dot V Z := by
  let J : Vec := fun i => D*X i-Y i-t*Z i
  have u : (q:ℤ) ∣ dot V J := Seven.dot_dvd V f
  rw [show D*dot V X-dot V Y-t*dot V Z=dot V J by unfold dot J;ring]
  exact u

structure Band (T : ℕ → Vec) (I : Finset ℕ) (L : ℕ) (Y Z : Vec) (δ D : ℤ) :
    Prop where
  primes : ∀ p ∈ I, Nat.Prime p
  cost : ∀ p ∈ I, Small T p L (evenPart δ Y Z) (oddPart Y Z) δ
  red : ∀ p ∈ I, Reduces p D δ Y Z (T p)

theorem Band.batch (b : Band T I L Y Z δ D)
    (s : V=evenPart δ Y Z ∨ V=oddPart Y Z) (h : ∀ p ∈ I, |dot V (T p)| ≤ H) :
    Batch T I L (evenPart δ Y Z) (oddPart Y Z) V δ H D (dot V Y) (dot V Z) := by
  refine ⟨b.primes,s,h,b.cost,fun p g => ?_⟩
  obtain ⟨t,m,f⟩ := b.red p g
  exact ⟨t,m,reduces_line m f,reduces_dot f V⟩

#print axioms Band.batch

end
end ThreeCubesResearch.Shared
