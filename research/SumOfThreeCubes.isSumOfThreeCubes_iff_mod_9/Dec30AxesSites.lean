import Dec30AxesSmooth

/-! A shared modulus for every pair of neighbors. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}


def scale (p ℓ : ℕ) (x : Site) := p^x.1*ℓ^x.2

def common (x y : Site) : Site := (min x.1 y.1,min x.2 y.2)

theorem scale_smooth (x : Site) : Smooth p ℓ (scale p ℓ x) := ⟨x.1,x.2,rfl⟩

theorem above (w : Twin D A E p ℓ) (x : Site) : rad x< scale p ℓ x := by
  apply Nat.lt_two_pow_self.trans_le
  rw [rad,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left w.left.prime.two_le _)
    (Nat.pow_le_pow_left w.right.prime.two_le _)

theorem lower_dvd (x y : Site) : scale p ℓ (common x y)∣scale p ℓ x :=
  mul_dvd_mul (Nat.pow_dvd_pow _ (min_le_left ..)) (Nat.pow_dvd_pow _ (min_le_left ..))

theorem comm (x y : Site) : common x y=common y x := by simp [common,min_comm]

theorem close_scale (w : Twin D A E p ℓ) {x y : Site} (h : Near x y) :
    scale p ℓ x≤ p*ℓ*scale p ℓ (common x y) := by
  unfold scale common
  simp only
  rw [mul_mul_mul_comm,←pow_succ',←pow_succ']
  unfold Near at h
  exact Nat.mul_le_mul (pow_le_pow_right₀ w.left.prime.pos (by omega))
    (pow_le_pow_right₀ w.right.prime.pos (by omega))

theorem large_common (w : Twin D A E p ℓ) {x y : Site} {N : ℕ} (h : Near x y)
    (a : N+2≤ rad x) : N≤ scale p ℓ (common x y) := by
  apply le_trans _ (above w (common x y)).le
  unfold rad at a ⊢
  unfold common
  simp only
  unfold Near at h
  omega

structure Span (p ℓ X Y : ℕ) : Prop where
  smooth : Smooth p ℓ X
  pos : 0< X
  sub : X∣Y
  top : Y≤ p*ℓ*X

theorem span (w : Twin D A E p ℓ) {x y : Site} (h : Near x y) :
    Span p ℓ (scale p ℓ (common x y)) (scale p ℓ x) :=
  ⟨scale_smooth _,(Nat.zero_le _).trans_lt (above w _),lower_dvd ..,close_scale w h⟩

#print axioms span
#print axioms large_common

end ThreeCubesResearch.Axes
