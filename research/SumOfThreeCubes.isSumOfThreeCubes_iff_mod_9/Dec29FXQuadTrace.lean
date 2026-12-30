import Dec29FXAllScalar

/-! Explicit Eisenstein traces and the exact scalar comparison at a shared modulus. -/

namespace ThreeCubesResearch.FX.Quad
open ThreeCubesResearch.Stride ThreeCubesResearch.FX.Mesh ThreeCubesResearch.FX.AllMetric
variable {A B C a b z n k : ℤ} {q : ℕ} {x y v : Vec}

def first (a b A B C : ℤ) : Vec :=
  ![(2*a-b)*A^2, (-a+2*b)*B^2, (-a-b)*C^2]

def second (a b A B C : ℤ) : Vec :=
  ![(-a-b)*A^2,(2*a-b)*B^2,(-a+2*b)*C^2]

def projected (B C : ℤ) (x : Vec) : ℤ := B^2*x 1-C^2*x 2

def axis (z A B C : ℤ) : Vec := ![A^2,z^2*B^2,z*C^2]

theorem traces_parallel
    (hf : (q:ℤ) ∣ z^2+z+1) (hp : (q:ℤ) ∣ a+b*z^2) (A B C : ℤ) :
    Mesh.congr q (first a b A B C) ((2*a-b) • axis z A B C) ∧
    Mesh.congr q (second a b A B C) ((-a-b) • axis z A B C) := by
  have h (d f : ℤ) := dvd_add (dvd_mul_of_dvd_right hp d) (dvd_mul_of_dvd_right hf f)
  constructor
  · intro i
    fin_cases i <;> simp [first,axis]
    · convert h (-(1+2*z^2)*B^2) (2*b*(z^2-z+1)*B^2) using 1 <;> try rfl
      ring
    · convert h (-(1+2*z)*C^2) (b*(2*z-1)*C^2) using 1 <;> try rfl
      ring
  · intro i
    fin_cases i <;> simp [second,axis]
    · convert h ((2+z^2)*B^2) (-b*(z^2-z+1)*B^2) using 1 <;> try rfl
      ring
    · convert h ((-1+z)*C^2) (b*(2-z)*C^2) using 1 <;> try rfl
      ring

theorem projector (a b A B C : ℤ) (x : Vec) :
    (2*a-b)*dot (second a b A B C) x - (-a-b)*dot (first a b A B C) x =
                     3*(a^2-a*b+b^2)*projected B C x := by
  simp [dot,first,second,projected]
  ring

theorem compare_one (hq : 0 < q) (h3 : IsCoprime (q:ℤ) 3)
    (hx : (q:ℤ)^2 ∣ cube x-n) (hy : (q:ℤ)^2 ∣ cube y-n)
    (hxy : Mesh.congr q y x) (hv : Mesh.congr q v (k • Grad x))
    (hs : 3*sz v*(sz y+sz x) < (q:ℤ)^2) : dot v y = dot v x := by
  have he := scalar_modulus hq h3 hx hy hxy hv
  by_contra e
  have hle := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr e)) ((dvd_abs ..).mpr he)
  apply hs.not_ge
  exact hle.trans ((abs_sub _ _).trans ((add_le_add (dot_size v y)
    (dot_size v x)).trans_eq (mul_add _ _ _).symm))

theorem compare_two {k' : ℤ} (hq : 0 < q) (h3 : IsCoprime (q:ℤ) 3)
    (hx : (q:ℤ)^2 ∣ cube x-n) (hy : (q:ℤ)^2 ∣ cube y-n)
    (hxy : Mesh.congr q y x) (hn : a^2-a*b+b^2 ≠ 0)
    (hv : Mesh.congr q (first a b A B C) (k • Grad x))
    (hw : Mesh.congr q (second a b A B C) (k' • Grad x))
    (hs : 3*sz (first a b A B C)*(sz y+sz x) < (q:ℤ)^2)
    (ht : 3*sz (second a b A B C)*(sz y+sz x) < (q:ℤ)^2) :
    projected B C y = projected B C x := by
  have f := compare_one hq h3 hx hy hxy hv hs
  have g := compare_one hq h3 hx hy hxy hw ht
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (3:ℤ) ≠ 0) hn)
  rw [←projector a b A B C y,←projector a b A B C x, f, g]

theorem conjugate_jump {R : Type*} [CommRing R] (B C z : R) :
    (B^2*(B*z)-C^2*(C*z^2))-(B^2*(B*z^2)-C^2*(C*z)) =
       (z-z^2)*(B^3+C^3) := by ring

#print axioms traces_parallel
#print axioms projector
#print axioms compare_one
#print axioms compare_two
#print axioms conjugate_jump
end ThreeCubesResearch.FX.Quad
