import Dec29DyadicCountRow

/-! At an uncancelled prime, equal displacements in the tangent plane occur only far apart. -/
namespace ThreeCubesResearch.DyadicCount

open Stride Block

variable {n D : ℤ} {A : Vec} {T : ℕ → Vec} {p h r i j : ℕ} {u : Fin 3} {W : ℕ → Vec}

theorem Row.separate (f : Row n T) (l : Limit n D A T)
    (nc : coeff A u≠0) (hp : p.Prime) (o : Odd p)
    (rh : r≤h) (pa : ¬(p:ℤ)^r∣A u-D*T (p^r) u)
    (e : ∀ k, A-D • T (2^k*p^h)=(2:ℤ)^k • W k)
    (a : polar (W i) A=0) (z : W i=W j) (b : i< j) :
    (p^h)^2 ≤ factor p r (coeff A u)*(j-i) := by
  have d := pow_pos hp.pos h
  let X := T (2^i*p^h)
  have c := collision (f.depth d i) (f.depth d j) (f.link d i j) (e i)
    (show A-D • T (2^j*p^h)=(2:ℤ)^j • W i by rw [z];exact e j)
  have q : polar (A-D • X) A=0 := by
    unfold X
    rw [e]
    have v : polar ((2:ℤ)^i • W i) A = 2^i*polar (W i) A := by simp [polar];ring
    rw [v,a,mul_zero]
  have k : ¬ (p:ℤ)^r ∣ (A-D • X) u := by
    intro t
    have v : (p:ℤ)^r ∣ X u-T (p^r) u := by
      simpa only [Nat.cast_pow,X] using f.compatible (p^r) (2^i*p^h)
        (pow_pos hp.pos _) (by positivity) ((pow_dvd_pow _ rh).trans (dvd_mul_left _ _)) u
    apply pa
    rw [show A u-D*T (p^r) u=A u-D*X u+D*(X u-T (p^r) u) by ring]
    exact dvd_add t (dvd_mul_of_dvd_right v _)
  have y := f.depth d i
  rw [← Nat.cast_pow] at c y
  have m := eliminate (U:=A) (W:=A-D • X) (X:=X) rfl l.level q y c u
  rw [←pow_mul] at m ⊢
  exact spacing hp o b k nc m

#print axioms Row.separate

end ThreeCubesResearch.DyadicCount
