import Dec30AxesTiny

/-! A point meeting both axis congruences meets the congruence at the product. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {X Y : ℕ} {x y : ℤ}

def Plane (A : Vec) (T : ℕ → Vec) (E b X : ℕ) (x y : ℤ) :=
  Lattice A (atPower T E b X) (X^(depth b)) x y

theorem Plane.drop (f : Fixed n D A E T) (a : 0< X) (c : 0< Y) (k : X∣Y)
    (h : Plane A T E b Y x y) : Plane A T E b X x y :=
  Lattice.lower h (pow_dvd_pow_of_dvd k _) (at_common f a c k)

theorem Plane.join (f : Fixed n D A E T) (a : 0< X) (c : 0< Y) (k : X.Coprime Y)
    (h : Plane A T E b X x y) (v : Plane A T E b Y x y) :
    Plane A T E b (X*Y) x y := by
  let V := atPower T E b (X*Y)
  have r : Lattice A V (X^(depth b)) x y :=
    Lattice.lower h (dvd_refl _) (fun i =>
      dvd_sub_comm.mp (at_common (b:=b) f a (by positivity) (dvd_mul_right X Y) i))
  have s : Lattice A V (Y^(depth b)) x y :=
    Lattice.lower v (dvd_refl _) (fun i =>
      dvd_sub_comm.mp (at_common (b:=b) f c (by positivity) (dvd_mul_left Y X) i))
  have co : IsCoprime (↑(X^(depth b):ℕ):ℤ) (↑(Y^(depth b):ℕ):ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using k.pow (depth b) (depth b))
  change (↑((X*Y)^(depth b):ℕ):ℤ)∣x*slope A V 2-y*slope A V 1
  rw [mul_pow,Nat.cast_mul]
  exact co.mul_dvd r s

theorem no_tiny (f : Fixed n D A E T) (w : Twin D A E p ℓ) (u : Frozen b D A T)
    (pb : 0< b) {C : ℤ} (c : 1≤ C) :
    ∃ N : ℕ, ∀ X : ℕ, N≤ X → Smooth p ℓ X → ∀ x y : ℤ, (x≠0 ∨ y≠0) →
      |x|≤ C*(X:ℤ)^(m b) → |y|≤ C*(X:ℤ)^(m b) → ¬Plane A T E b X x y := by
  let K := 3+(1+2*(E:ℤ))*C
  have hk : 0≤(1+2*(E:ℤ))*C := by positivity
  have ke : Enough E K C := ⟨c,by unfold K;omega,by unfold K;omega⟩
  obtain ⟨L,z⟩ := late f w u pb (by have := ke.lo;omega : 0≤ K)
  refine ⟨L+1,fun X s t x y ne a d o => ?_⟩
  have xp : 0< X := by omega
  obtain ⟨cnt,ex⟩ := z X (by omega) t
  obtain ⟨v,mk⟩ := Switch.mark cnt (by positivity) o
  exact Axes.tiny pb f.pos xp ex ke ne mk a d

#print axioms Plane.join
#print axioms no_tiny

end ThreeCubesResearch.Axes
