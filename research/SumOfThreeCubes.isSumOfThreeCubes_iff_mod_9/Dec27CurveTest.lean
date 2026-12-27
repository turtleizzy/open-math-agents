import Dec27CurveHom
import Dec27HermitianCriterion

/-! Only the two ratios and one residue modulo three need testing. -/

namespace ThreeCubesResearch.CurveScale
open SumOfThreeCubes

def X (p b d : ℤ) : ℚ := p/(3*(b:ℚ)*d)
def Y (p u m b d : ℤ) : ℚ := (9*(u:ℚ)*m-p)/(3*(b:ℚ)*d)
def Z (g m b d : ℤ) : ℚ := (m:ℚ)*g/(b*d)

variable {n u m b d c l p g : ℤ}

theorem outputs (hn : n ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (hc : IsCoprime u (3*m))
    (hm : m=n*b^3) (hl : p=c*g+3*u*l)
    (h : p^3+(9*u*m-p)^3+(3*m*g)^3=m*(3*d)^3) :
    (X p b d)^3+(Y p u m b d)^3+(Z g m b d)^3=n ∧
    (Whole (X p b d) (Y p u m b d) (Z g m b d) ↔ Test n u g b d) := by
  have nb : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  have nd : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  have hm' : (m:ℚ)=n*(b:ℚ)^3 := by exact_mod_cast hm
  have hl' : (p:ℚ)=c*(g:ℚ)+3*u*l := by exact_mod_cast hl
  have h' : (p:ℚ)^3+(9*(u:ℚ)*m-p)^3+(3*(m:ℚ)*g)^3=m*(3*(d:ℚ))^3 := by
    exact_mod_cast h
  have he : (X p b d)^3+(Y p u m b d)^3+(Z g m b d)^3=n := by
    unfold X Y Z
    field_simp
    linear_combination h' + 27*(d:ℚ)^3 * hm'
  refine ⟨he, test_iff (d := (d:ℚ)/b^2) (P := c) (L := l) hn hb
    (div_ne_zero nd (pow_ne_zero 2 nb)) (by field_simp) hc he ?_ ?_ ?_⟩
  · unfold X Y
    rw [hm']
    field_simp
    ring
  · unfold Z
    rw [hm']
    field_simp
  · unfold X Y Z
    rw [hl']
    field_simp
    ring

theorem represents {x y z : ℚ} (hw : Whole x y z) (he : x^3+y^3+z^3=n) :
    IsSumOfThreeCubes n := by
  obtain ⟨a,b,c,rfl,rfl,rfl⟩ := hw
  exact ⟨a,b,c,by exact_mod_cast he.symm⟩

namespace Hom

variable {v h k : ℤ}

theorem coprime (hv : IsCoprime v k) (ht : IsCoprime (U v k) 3) :
    IsCoprime (U v k) (3*M v h k) := by
  apply ht.mul_right
  have h1 : IsCoprime v (M v h k) := by
    rw [show M v h k = -(k^3)+(v^2+3*v*k+3*k^2+3*k*h)*v by unfold M; ring]
    exact hv.pow_right.neg_right.add_mul_right_right _
  have h2 : IsCoprime k (M v h k) := by
    rw [show M v h k = v^3+(3*v^2+3*v*k-k^2+3*v*h)*k by unfold M; ring]
    exact hv.symm.pow_right.add_mul_right_right _
  exact h1.mul_left h2

structure Data (n v h k g b : ℤ) : Prop where
  hn : n ≠ 0
  hb : b ≠ 0
  hd : D v h k g ≠ 0
  hv : IsCoprime v k
  ht : IsCoprime (U v k) 3
  hr : R v h k=k*g
  hm : M v h k=n*b^3

theorem exact_test (a : Data n v h k g b) :
    let p := P v h k g
    let d := D v h k g
    let m := M v h k
    let u := U v k
    (X p b d)^3+(Y p u m b d)^3+(Z g m b d)^3=n ∧
    (Whole (X p b d) (Y p u m b d) (Z g m b d) ↔ Test n u g b d) := by
  have hp : P v h k g=C v h k g*g+3*U v k*L v h k := by unfold P U; ring
  exact outputs a.hn a.hb a.hd (coprime a.hv a.ht) a.hm hp (cubes a.hr)

theorem solution (a : Data n v h k g b) (ht : Test n (U v k) g b (D v h k g)) :
    IsSumOfThreeCubes n :=
  represents ((exact_test a).2.mpr ht) (exact_test a).1

#print axioms exact_test
#print axioms solution

end Hom
end ThreeCubesResearch.CurveScale
