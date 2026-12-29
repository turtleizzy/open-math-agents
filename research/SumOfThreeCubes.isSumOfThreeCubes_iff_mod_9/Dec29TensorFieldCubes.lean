import Dec29TensorFieldUnit
import Dec29MapThreeGlobal

/-! Cube classes after adjoining a cube root of three. -/
namespace ThreeCubesResearch.TensorField

open Polynomial MapThree
noncomputable section

instance threeFact : Fact (Irreducible (X^3-C (3:K))) :=
  ⟨X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 3) three⟩

abbrev L := RootRing (3:K)
def ι : K →+* L := AdjoinRoot.of (X^3-C (3:K))

theorem descend {c : K} {x : L} (hx : x^3=ι c) :
    ∃ (i : ℕ) (y : K), i < 3 ∧ c=3^i*y^3 := by
  obtain ⟨y,h|h|h⟩ := MapThree.linked three hx
  · exact ⟨0,y,by decide,by simpa using h⟩
  · exact ⟨1,y,by decide,by simpa using h⟩
  exact ⟨2,y,by decide,h⟩

theorem rational_exclusion {b : ℚ} (hb : ¬Linked 3 b) (x : L) : x^3≠b := by
  intro h
  obtain ⟨i,y,hi,hy⟩ := descend (c:=(b:K)) (x:=x) (by rw [map_ratCast];exact h)
  obtain ⟨z,hz⟩ := ground (b:=b/3^i) (x:=y) (by
    push_cast
    rw [eq_div_iff (pow_ne_zero i (by norm_num) : (3:K)^i≠0),mul_comm]
    exact hy.symm)
  apply hb
  have he := (eq_div_iff (by positivity : (3:ℚ)^i≠0)).mp hz
  rw [mul_comm] at he
  refine ⟨z,?_⟩
  interval_cases i <;> simp_all

theorem weighted_exclusion {q : ℚ} {j : ℕ}
    (hq : q≠0) (hj : j=1 ∨ j=2) (x : L) : x^3≠q*(ι u)^j := by
  intro h
  obtain ⟨i,y,_,hy⟩ := descend (c:=(q:K)*u^j) (x:=x) (by rw [map_mul,map_pow,map_ratCast];exact h)
  have he : y^3=(((q/3^i:ℚ):K)*u^j) := by
    push_cast
    field_simp
    linear_combination -hy
  have hn : q/3^i≠0 := div_ne_zero hq (by positivity)
  rcases hj with rfl|rfl
  · rw [pow_one] at he
    exact unit_not_scaled hn y he
  exact sq_not_scaled hn y he

#print axioms descend
#print axioms rational_exclusion
#print axioms weighted_exclusion
end

end ThreeCubesResearch.TensorField
