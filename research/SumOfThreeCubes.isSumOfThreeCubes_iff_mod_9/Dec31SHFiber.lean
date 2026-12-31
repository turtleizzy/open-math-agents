import Dec31SHBatch

/-! At a quadratic point above a rational first coordinate one of the two rational projections is irrational. -/
namespace ThreeCubesResearch.Shared

set_option maxHeartbeats 800000
noncomputable section

variable {p w s k j : ℕ} {a b c d x y z n u v m : ℤ}


open Stride FX.Mesh DyadicCount Finset
open scoped Classical

variable {T : ℕ → Vec} {A B X Y Z V W : Vec} {D R S C K H δ t : ℤ}
  {q m₀ h u₀ r L : ℕ} {I : Finset ℕ}


def oddPart (Y Z : Vec) : Vec := fun i => 2*Y i*Z i

def evenPart (δ : ℤ) (Y Z : Vec) : Vec := fun i => Y i^2+δ*Z i^2

structure Fiber (n D δ : ℤ) (Y Z : Vec) : Prop where
  irr : Anisotropic δ
  nz : Z ≠ 0
  first : Z 0=0
  off : Y 0^3 ≠ n*D^3
  realPart : cube Y+3*δ*polar Y Z=n*D^3
  radical : 3*polar Z Y+δ*cube Z=0

theorem Fiber.selector (f : Fiber n D δ Y Z) :
    ∃ V, (V=evenPart δ Y Z ∨ V=oddPart Y Z) ∧ dot V Z ≠ 0 := by
  by_cases u : dot (evenPart δ Y Z) Z ≠ 0
  · exact ⟨_,Or.inl rfl,u⟩
  by_cases v : dot (oddPart Y Z) Z ≠ 0
  · exact ⟨_,Or.inr rfl,v⟩
  have g : δ ≠ 0 := by
    intro e
    exact f.irr 1 0 (Or.inl one_ne_zero) (by simp [e])
  have h := f.radical
  have d := f.realPart
  replace u := not_not.mp u
  replace v := not_not.mp v
  have c : cube Z=0 := by
    apply mul_left_cancel₀ (show (2:ℤ)*δ ≠ 0 from mul_ne_zero (by decide) g)
    simp only [dot,evenPart,cube,polar] at u h ⊢
    linear_combination 3*u-h
  have l := f.first
  have e : Z 1 = -Z 2 := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).injective
    simp only [cube,l,zero_pow (by decide : (3:ℕ)≠0),zero_add] at c
    change Z 1^3=(-Z 2)^3
    rw [show (-Z 2)^3= -(Z 2^3) by ring]
    exact eq_neg_of_add_eq_zero_left c
  have w : Z 2 ≠ 0 := by
    intro z
    apply f.nz
    ext i
    fin_cases i <;> simp [l,e,z]
  have s : Y 1+Y 2=0 := by
    apply mul_right_cancel₀ (show (2:ℤ)*Z 2^2 ≠ 0 from mul_ne_zero (by decide) (pow_ne_zero _ w))
    simp only [dot,oddPart,l,e] at v
    linear_combination v
  have y := eq_neg_of_add_eq_zero_left s
  exfalso
  apply f.off
  simp only [cube,polar,l,e,y] at d
  linear_combination d

#print axioms Fiber.selector

end
end ThreeCubesResearch.Shared
