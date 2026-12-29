import Dec29CycleTests

/-! Recovery at any precision including the exact signed sum of three cubes. -/
namespace ThreeCubesResearch.CycleGrid

open CubicPath EisensteinResidual FixedGrid NormGrid QuadraticAlgebra

variable {n d m : ℤ} {X Y Z : Vec ℤ}

theorem pole_norm (n : ℤ) (X Y Z : Vec ℤ) :
    N n (pole n X Y Z) = N n (realPart X Y Z) * (col n X Y Z).norm := by
  rw [pole,NormGrid.norm_mul]
  change _ * N n (NormGrid.R n (mode X Y Z)) = _
  rw [norm_R];rfl

private theorem error_terms {D a b c u v r : ℤ}
    (g : a^3+n*b^3+n^2*c^3-3*n*a*b*c=r*(u^2-u*v+v^2))
    (i : m∣r-(u+v)) (j : m∣b-D) (k : m∣c) :
    m∣u^3+v^3+(-a)^3-n*D^3 := by
  have e : u^3+v^3+(-a)^3-n*D^3 =
      -(u^2-u*v+v^2)*(r-(u+v))+n*(b^2+b*D+D^2)*(b-D)+n*(n*c^2-3*a*b)*c := by
    linear_combination -g
  rw [e]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right i _) (dvd_mul_of_dvd_right j _))
    (dvd_mul_of_dvd_right k _)

theorem Tests.precision (h : Tests n d (27^3*m) X Y Z) :
    ∃ x y z : ℤ, col n X Y Z=⟨27*x,27*y⟩ ∧ -(pole n X Y Z).r=27*z ∧
      m∣x^3+y^3+z^3-n*d^3 := by
  obtain ⟨x,y,hc⟩ := h.shape.output
  have g := pole_norm n X Y Z
  rw [norm_formula] at g
  have r := error_terms g h.sum h.row.1 h.row.2
  rw [hc] at r
  let a := -(pole n X Y Z).r
  change 27^3*m ∣ (27*x)^3+(27*y)^3+a^3-n*(27*d)^3 at r
  obtain ⟨q,hq⟩ := r
  have dz : 27 ∣ a := by
    apply (Int.pow_dvd_pow_iff (n:=3) (by decide)).mp
    exact ⟨m*q-x^3-y^3+n*d^3,by linear_combination hq⟩
  obtain ⟨z,hz⟩ := dz
  rw [hz] at hq
  refine ⟨x,y,z,hc,hz,q,?_⟩
  apply mul_left_cancel₀ (show (27:ℤ)^3 ≠ 0 by decide)
  linear_combination hq

theorem Pass.sound (h : Pass n d 0) : SumOfThreeCubes.IsSumOfThreeCubes (n*d^3) := by
  obtain ⟨X,Y,Z,t⟩ := h
  rw [←mul_zero ((27:ℤ)^3)] at t
  obtain ⟨x,y,z,_,_,e⟩ := t.precision
  exact ⟨x,y,z,(sub_eq_zero.mp (zero_dvd_iff.mp e)).symm⟩

theorem Pass.exact (h : Pass n 1 0) : SumOfThreeCubes.IsSumOfThreeCubes n := by
  simpa using h.sound

theorem Pass.necessary (h : Pass n 1 (27^3*9)) : Good n := by
  obtain ⟨X,Y,Z,t⟩ := h
  obtain ⟨x,y,z,_,_,e⟩ := t.precision
  have g := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr e
  simp only [Int.cast_sub,Int.cast_add,Int.cast_pow,one_pow,mul_one] at g
  have tst : ∀ i j k : ZMod 9, i^3+j^3+k^3 ≠ 4 ∧ i^3+j^3+k^3 ≠ 5 := by decide +kernel
  unfold Good
  rw [show (9:ℤ)=((9:ℕ):ℤ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 9,
    ←ZMod.intCast_eq_intCast_iff _ _ 9,←sub_eq_zero.mp g]
  simpa only [Int.cast_ofNat,not_or] using tst x y z

#print axioms Tests.precision
#print axioms Pass.exact
#print axioms Pass.necessary

end ThreeCubesResearch.CycleGrid
