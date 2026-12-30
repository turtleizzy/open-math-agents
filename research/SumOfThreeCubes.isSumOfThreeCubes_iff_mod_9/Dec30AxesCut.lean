import Dec30AxesReduce
import Dec30AxesPlane

/-! Rounding away the common scalar at a pure prime power. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {X Y Z i : ℕ} {x y d : ℤ}

theorem cut_bounds (n : d≠0) (xp : 0< X) (zp : 0< Z)
    (r : X=Z*Y) (a : |d|≤(X:ℤ)^(2*m b))
    (k : (Z:ℤ)^(depth b)≤(p:ℤ)^(depth b)*|d|) (mb : 0< m b) :
    X≤ p^(depth b)*Y^(depth b) ∧
    ∀ h : ℤ, |d*h|≤(X:ℤ)^(2*m b) → |h|≤(p:ℤ)^(depth b)*(Y:ℤ)^(2*m b) := by
  have u : (1:ℤ)≤ Z := by omega
  have l : 2*m b≤ depth b := by unfold depth;omega
  constructor
  · have w := k.trans (mul_le_mul_of_nonneg_left a (by positivity))
    have e : (Z:ℤ)^(depth b)≤(p:ℤ)^(depth b)*(X:ℤ)^(2*m b) := w
    have s : Z^(depth b)≤ p^(depth b)*X^(2*m b) := by exact_mod_cast e
    apply le_of_mul_le_mul_left _ (show 0< X^(2*m b) by positivity)
    calc
      X^(2*m b)*X = X^(2*m b+1) := (pow_succ ..).symm
      _ ≤ X^(depth b) := pow_le_pow_right₀ xp (by unfold depth;omega)
      _ = Z^(depth b)*Y^(depth b) := by rw [r,mul_pow]
      _ ≤ (p^(depth b)*X^(2*m b))*Y^(depth b) := Nat.mul_le_mul_right _ s
      _ = _ := by ring
  · intro h z
    rw [abs_mul,r,Nat.cast_mul,mul_pow] at z
    apply le_of_mul_le_mul_left _ (abs_pos.mpr n)
    exact z.trans ((mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ u l).trans k)
      (by positivity : 0≤(Y:ℤ)^(2*m b))).trans_eq (by ring))

theorem cut (f : Fixed n D A E T) (pb : 0< m b) (hp : p.Prime) (e : X=p^i)
    (dn : d≠0) (a : |d|≤(X:ℤ)^(2*m b))
    (l : Plane A T E b X (d*x) (d*y))
    (u : |d*x|≤(X:ℤ)^(2*m b)) (v : |d*y|≤(X:ℤ)^(2*m b)) :
    ∃ k : ℕ, X≤ p^(depth b)*(p^k)^(depth b) ∧ Plane A T E b (p^k) x y ∧
      |x|≤(p:ℤ)^(depth b)*((p:ℤ)^k)^(2*m b) ∧
      |y|≤(p:ℤ)^(depth b)*((p:ℤ)^k)^(2*m b) := by
  have xp : 0< X := by rw [e];exact pow_pos hp.pos _
  obtain ⟨j,k,r,z,h⟩ := cut_scale hp e dn a
  have pp := hp.pos
  rw [←Nat.cast_pow] at z h
  obtain ⟨s,t⟩ := cut_bounds dn xp (by positivity) r a h pb
  refine ⟨k,s,?_,by simpa only [Nat.cast_pow] using t x u,by simpa only [Nat.cast_pow] using t y v⟩
  have yc : p^k∣X := by rw [r];exact dvd_mul_left ..
  let V := atPower T E b X
  have hh : (↑((p^j)^(depth b)*(p^k)^(depth b):ℕ):ℤ)∣
      d*(x*slope A V 2-y*slope A V 1) := by
    rw [←mul_pow,←r,mul_sub,←mul_assoc,←mul_assoc]
    exact l
  have q : Lattice A V ((p^k)^(depth b)) x y :=
    cancel_prime hp (pow_mul p j (depth b)).symm (pow_mul p k (depth b)).symm dn
      (by rw [Nat.cast_pow];exact z) hh
  exact Lattice.lower q (dvd_refl _) (at_common f (by positivity) xp yc)

#print axioms cut

end ThreeCubesResearch.Axes
