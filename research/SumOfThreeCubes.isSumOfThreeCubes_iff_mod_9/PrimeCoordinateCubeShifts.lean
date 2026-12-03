import RamifiedSignReversal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Integral endpoints with a prime third coordinate on the original slice. -/

namespace ThreeCubesResearch.PrimeCoordinateCubeShifts

/-- The two linear factors are recorded without dividing integer expressions. -/
theorem endpoint (p q a c : ℤ) (ha : 2*a=p+3*q) (hc : 2*c=p-3*q) :
    (a+3*p)^3+(c-3*p)^3+(-q-3*p)^3=p*a*c-q^3 := by
  have ea : a=c+3*q := by omega
  have ep : p=2*c+3*q := by omega
  rw [ea,ep]
  ring

theorem gap (p q a c : ℤ) (ha : 2*a=p+3*q) (hc : 2*c=p-3*q) :
    p^3-4*(p*a*c)=9*p*q^2 := by
  have ea : a=c+3*q := by omega
  have ep : p=2*c+3*q := by omega
  rw [ea,ep]
  ring

/-- An inert prime factor alone precludes all integral pairs on the input slice. -/
theorem no_input_pair {p : ℕ} (prime : p.Prime) (inert : p%3=2)
    {q a c : ℤ} (hq : q ≠ 0) (ha : 2*a=(p:ℤ)+3*q) (hc : 2*c=(p:ℤ)-3*q)
    (hD : 0<(p:ℤ)*a*c) (x y : ℤ) : x^3+y^3≠(p:ℤ)*a*c := by
  intro eq
  have mul : (p:ℤ) ∣ x^3+y^3 := ⟨a*c, by rw [eq]; ring⟩
  have bound := RamifiedSignReversal.inert_bound prime inert x y (eq.symm ▸ hD) mul
  rw [eq] at bound
  have hp : 0<(p:ℤ) := by exact_mod_cast prime.pos
  have positive : 0<9*(p:ℤ)*q^2 := by positivity
  linarith only [gap p q a c ha hc,bound,positive]

theorem first_example :
    (409:ℤ)^3+(-302:ℤ)^3+(-344:ℤ)^3=166737 ∧
    ∀ x y : ℤ, x^3+y^3+(-23:ℤ)^3≠166737 := by
  refine ⟨by norm_num,?_⟩
  intro x y eq
  apply no_input_pair (p:=107) (by norm_num) (by decide) (q:=23) (a:=88) (c:=19)
    (by decide) (by decide) (by decide) (by decide) x y
  norm_num at eq ⊢
  omega

/-- Finite selections at the two bad places of a fixed odd target. -/
theorem select_two (d : ZMod 16) (hd : IsUnit d) :
    ∃ v : ZMod 16, IsUnit v ∧ v^3+d=8 := by
  revert d
  decide

theorem select_seven (d : ZMod 7) :
    ∃ v : ZMod 7, v≠0 ∧ (v^3+d=1 ∨ v^3+d=2 ∨ v^3+d=5 ∨ v^3+d=6) := by
  revert d
  decide

set_option maxRecDepth 8192 in
/-- The numerical noncube input used by the three-isogeny upper bound. -/
theorem rank_example_arithmetic :
    Nat.Prime 353 ∧ Nat.Prime 1613 ∧ Nat.Prime 167 ∧ Nat.Prime 277 ∧
    (167:ZMod 277)^92=160 ∧
    (6175:ℤ)^3+(-4562:ℤ)^3+(-5192:ℤ)^3=552939159 ∧
    ∀ x y : ℤ, x^3+y^3+(-353:ℤ)^3≠552939159 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, ?_⟩
  intro x y eq
  apply no_input_pair (p:=1613) (by norm_num) (by decide) (q:=353) (a:=1336) (c:=277)
    (by decide) (by decide) (by decide) (by decide) x y
  norm_num at eq ⊢
  omega

theorem noncube_of_power {l : ℕ} [Fact l.Prime] {u : ZMod l} {d : ℕ}
    (hd : 3*d=l-1) (hu : u≠0) (h : u^d≠1) (x : ZMod l) : x^3≠u := by
  intro eq
  have hx : x≠0 := by rintro rfl; simp_all
  exact h (by rw [←eq,←pow_mul,hd,ZMod.pow_card_sub_one_eq_one hx])

set_option maxRecDepth 8192 in
theorem auxiliary_rank_example :
    Nat.Prime 1019 ∧ Nat.Prime 4799 ∧ Nat.Prime 491 ∧ Nat.Prime 67 ∧
    (491:ZMod 13)^4=3 ∧ (67:ZMod 13)^4=3 ∧ (13:ZMod 67)^22=37 ∧
    (18325:ℤ)^3+(-13526:ℤ)^3+(-15416:ℤ)^3=15360671253 ∧
    ∀ x y : ℤ, x^3+y^3+(-1019:ℤ)^3≠15360671253 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide, by decide,
    by decide, by norm_num, ?_⟩
  intro x y eq
  apply no_input_pair (p:=4799) (by norm_num) (by decide) (q:=1019) (a:=3928) (c:=871)
    (by decide) (by decide) (by decide) (by decide) x y
  norm_num at eq ⊢
  omega

/-- Variable integral chord parameter for a fixed input prime. -/
theorem endpoint_general (q a c k : ℤ) (h : a-c=3*q*k) :
    (a+3*(a+c)*k^3)^3+(c-3*(a+c)*k^3)^3+(-q-3*(a+c)*k^2)^3=
      (a+c)*a*c-q^3 := by
  rw [show a=c+3*q*k by omega]
  ring

/-- Two local Kummer conditions exclude independent dimensions once one class
survives the first local test and fails the second. -/
theorem two_local_drops {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (L P S : Submodule K V) (B t : V)
    (dim : Module.finrank K V=4) (atL : S≤L) (atP : S≤P)
    (hB : B∉L) (ht : t∈L) (htP : t∉P) : Module.finrank K S≤2 := by
  have nl : L ≠ ⊤ := by
    intro eq
    apply hB
    rw [eq]
    exact Submodule.mem_top
  have lt : S < L := lt_of_le_of_ne atL (by
    intro eq
    exact htP (atP (eq.symm ▸ ht)))
  have h1 := Submodule.finrank_lt nl
  have h2 := Submodule.finrank_lt_finrank_of_lt lt
  omega

#print axioms endpoint
#print axioms gap
#print axioms no_input_pair
#print axioms first_example
#print axioms select_two
#print axioms select_seven
#print axioms rank_example_arithmetic
#print axioms noncube_of_power
#print axioms auxiliary_rank_example
#print axioms endpoint_general
#print axioms two_local_drops

end ThreeCubesResearch.PrimeCoordinateCubeShifts
