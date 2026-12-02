import ResidualSieve
import CubeFreeResidual

/-! Conditions involving the binomial equation and the two remaining cubes
at the same time. There is no upper bound on any coordinate or on the scale. -/

namespace ThreeCubesResearch.JoinedResidualSieve

private def allowed7 (m : ℕ) := [1,2,5,6].contains (m%7)
private def allowed9 (m : ℕ) := [2,7].contains (m%9)

def possible (m : ℕ) := ResidualSieve.possible m && allowed7 m && allowed9 m

private theorem seven : ∀ m u z : ZMod 7, z^3 + m*u^3 = 114 →
    (∃ x y : ZMod 7, x^3+y^3=m*u^3) → allowed7 m.val=true := by decide +kernel

private theorem nine : ∀ m u z : ZMod 9, z^3 + m*u^3 = 114 →
    (∃ x y : ZMod 9, x^3+y^3=m*u^3) → allowed9 m.val=true := by decide +kernel

theorem necessary {x y z u : ℤ} {m : ℕ}
    (h : x^3+y^3+z^3=114) (e : z^3+(m:ℤ)*u^3=114) : possible m=true := by
  have red (q : ℕ) : (z:ZMod q)^3 + (m:ZMod q)*(u:ZMod q)^3=114 := by
    exact_mod_cast congrArg (fun v : ℤ => (v:ZMod q)) e
  have pair : x^3+y^3=(m:ℤ)*u^3 := by linear_combination h-e
  have redpair (q : ℕ) : ∃ a b : ZMod q, a^3+b^3=(m:ZMod q)*(u:ZMod q)^3 := by
    refine ⟨x,y,?_⟩
    exact_mod_cast congrArg (fun v : ℤ => (v:ZMod q)) pair
  have h7 := seven _ _ _ (red 7) (redpair 7)
  have h9 := nine _ _ _ (red 9) (redpair 9)
  simp only [allowed7,ZMod.val_natCast,Nat.mod_mod] at h7
  simp only [allowed9,ZMod.val_natCast,Nat.mod_mod] at h9
  simp only [possible,Bool.and_eq_true]
  exact ⟨⟨ResidualSieve.necessary e,h7⟩,h9⟩

private theorem small : (List.range 83).all (fun m => !(possible m))=true := by decide +kernel

theorem cofactor_ge_83 {x y z u : ℤ} {m : ℕ}
    (h : x^3+y^3+z^3=114) (e : z^3+(m:ℤ)*u^3=114) : 83≤m := by
  by_contra! bound
  have bad := List.all_eq_true.mp small m (List.mem_range.mpr bound)
  simp [necessary h e] at bad

theorem rational_cube_sum {x y z u : ℤ} {m : ℕ} (hu : u≠0)
    (h : x^3+y^3+z^3=114) (e : z^3+(m:ℤ)*u^3=114) :
    (x/u : ℚ)^3+(y/u : ℚ)^3=m := by
  have pair : (x:ℚ)^3+y^3=(m:ℚ)*u^3 := by
    exact_mod_cast (show x^3+y^3=(m:ℤ)*u^3 by linear_combination h-e)
  rw [div_pow,div_pow,←add_div,pair]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (by exact_mod_cast hu))

end ThreeCubesResearch.JoinedResidualSieve
