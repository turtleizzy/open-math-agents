import Dec29CycleSplit

/-! Classification of the signed levels with integral lifts of scalar one at all finite moduli. -/
namespace ThreeCubesResearch.CycleGrid

open CubicPath EisensteinResidual FixedGrid NormGrid QuadraticAlgebra

variable {n : ℤ}

def Good (n : ℤ) : Prop := ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])

theorem full_one (j : Good n) (u : ¬Ramified n) (M : ℕ) (m : M≠0) :
    Full (n:ZMod M) 1 := by
  suffices Full (n:ZMod M) (↑(1:ℤ)) by simpa using this
  refine finite_all (m:=1) ?_ M m
  intro p k hp hk
  rw [Int.cast_one]
  by_cases e : p=3
  · subst p
    change ¬(n%9=4 ∨ n%9=5) at j
    unfold Ramified at u
    by_cases t : n%9=1 ∨ n%9=8
    · exact branch hk t
    by_cases q : (n-1)%9=1 ∨ (n-1)%9=8
    · obtain ⟨z,hz⟩ := root_three k q
      push_cast at hz
      exact constant (x:=1) (z:=z) (by linear_combination hz) (Or.inl rfl)
    obtain ⟨z,hz⟩ := root_three (b:=n+1) k (by omega)
    push_cast at hz
    exact constant (x:= -1) (z:=z) (by linear_combination hz) (Or.inr rfl)
  let : Fact p.Prime := ⟨hp⟩
  exact local_regular e hk

private theorem im9 (n : ZMod 9) (B : Vec (E (ZMod 9))) : 3*(N (put n) B).im=0 := by
  have z : (9:ZMod 9)=0 := by decide
  have e : put n^2=put (n^2) := by
    apply QuadraticAlgebra.ext <;> simp [put,pow_two]
  have h (b : E (ZMod 9)) : 3*(b^3).im=0 := by
    rw [imag_cube]
    linear_combination (b.re*b.im*(b.re-b.im))*z
  have m (t : ZMod 9) (b : E (ZMod 9)) : (put t*b).im=t*b.im := by
    simp [put]
  have aux : 3*put n*B.r*B.s*B.t=put 3*(put n*B.r*B.s*B.t) := by
    rw [show (3:E (ZMod 9))=put 3 by
      rw [show (3:E (ZMod 9))=1+1+1 by ring]
      apply QuadraticAlgebra.ext <;> norm_num [put]]
    ring
  rw [N,e,aux,im_sub,im_add,im_add,m,m,m]
  linear_combination h B.r+n*h B.s+n^2*h B.t-
    (put n*B.r*B.s*B.t).im*z

theorem not_ramified (h : Local n 1) : ¬Ramified n := by
  intro j
  obtain ⟨U,V,x,y,z,a,e⟩ := h.full one_ne_zero 9 (by decide)
  have g := im9 n V
  rw [a.col] at g
  simp only [Int.cast_one,one_mul] at g
  have t : ∀ i j k : ZMod 9, 3*j=0 →
      i^3+j^3+k^3 ≠ 3 ∧ i^3+j^3+k^3 ≠ 6 := by decide +kernel
  have a := t x y z g
  rw [e] at a
  have f : n % 9=3 ∨ n % 9=6 := by unfold Ramified at j; omega
  have w : n≡3 [ZMOD 9] ∨ n≡6 [ZMOD 9] := f
  rw [show (9:ℤ)=((9:ℕ):ℤ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 9,
    ←ZMod.intCast_eq_intCast_iff _ _ 9] at w
  exact (not_or.mpr a) (by simpa using w)

theorem local_one : Local n 1 ↔ Good n ∧ ¬Ramified n := by
  refine ⟨fun h => ⟨h.admissible one_ne_zero,not_ramified h⟩,?_⟩
  rintro ⟨j,u⟩ M m
  simpa only [Int.cast_one] using (full_one j u M m).soluble

#print axioms full_one
#print axioms local_one

end ThreeCubesResearch.CycleGrid
