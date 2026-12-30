import Dec30QCReturnTrim

/-! Turning the local cubic, linear, and tangent conditions into exact rational identities. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem Raw.level (e : Raw p i h U A D) (y : Fit p h n)
    (z : cube U ≡ n [ZMOD (p:ℤ)^i]) (s : 4*h+4 < i) : cube A=n*D^3 := by
  have b := e.near.cube
  rw [Stride.cube_scale] at b
  apply sub_eq_zero.mp
  apply (e.fa.cube.sub (y.mul (e.fd.pow 3))).cut (by omega : _ < i)
  rw [mul_comm n]
  exact (b.trans (z.mul_left _)).symm.dvd

theorem Raw.linear (e : Raw p i h U A D) (b : Box p h W) (g : Fit p h t)
    (z : dot W U=t) (s : 2*h+3 < i) : dot W A=D*t := by
  apply sub_eq_zero.mp
  apply ((b.dot e.fa).sub (e.fd.mul g)).cut (by omega : _ < i)
  have w := (e.near.dot W).symm.dvd
  rwa [MeshContact.dot_scale,z] at w

theorem Raw.polar (e : Raw p i h U A D) (b : Box p h W)
    (z : (p:ℤ)^i ∣ polar W U) (s : 3*h+2 < i) : polar W A=0 := by
  apply (b.polar e.fa).cut (by omega : _ < i)
  have w := (e.near.polar W).symm.dvd
  rw [Stride.polar_scale] at w
  exact (dvd_sub_left (dvd_mul_of_dvd_right z _)).mp w

theorem Raw.grad (e : Raw p i h U A D) (b : Box p h W)
    (y : Fit p h n) (g : Fit p h t)
    (z : Near p i (n • W) (t • Grad U)) (s : 4*h+1 < i) :
    ∀ j, n*D^2*W j=t*A j^2 := by
  intro j
  apply sub_eq_zero.mp
  apply (((y.mul (e.fd.pow 2)).mul (b j)).sub (g.mul ((e.fa j).pow 2))).cut (by omega : _ < i)
  have u : A j ≡ D*U j [ZMOD (p:ℤ)^i] := e.near j
  have v : n*W j ≡ t*U j^2 [ZMOD (p:ℤ)^i] := z j
  have w : D^2*(n*W j) ≡ t*(D*U j)^2 [ZMOD (p:ℤ)^i] := by
    rw [mul_pow,mul_left_comm t]
    exact v.mul_left _
  rw [show n*D^2*W j=D^2*(n*W j) by ring]
  exact (w.trans ((u.pow 2).mul_left _).symm).symm.dvd

#print axioms Raw.level
#print axioms Raw.linear
#print axioms Raw.polar
#print axioms Raw.grad

end
end Return

end ThreeCubesResearch.QC
