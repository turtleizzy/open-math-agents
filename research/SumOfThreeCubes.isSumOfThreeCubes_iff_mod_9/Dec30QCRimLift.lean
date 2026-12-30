import Dec30QCRimRadical

/-! One common small denominator for all three coordinates at full composite precision. -/
namespace ThreeCubesResearch.QC

namespace Rim
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band
variable {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

structure Lift (q h : ℕ) (X A : Vec) (D : ℤ) : Prop where
  nz : D ≠ 0
  fd : Fit 2 h D
  fa : Box 2 h A
  near : Near q 1 A (D • X)

theorem Data.lift (s : Data n t q h W U) (ph : 0 < h) (k : 20*h < j) (lo : 2^j ≤ q) :
    ∃ A D, Lift q (60*h) U A D := by
  obtain ⟨a,x,pa,fa,fx,xa⟩ := s.one ph k lo 0
  obtain ⟨b,y,pb,fb,fy,yb⟩ := s.one ph k lo 1
  obtain ⟨c,z,pc,fc,fz,zc⟩ := s.one ph k lo 2
  let A : Vec := ![b*c*x,a*c*y,a*b*z]
  refine ⟨A,a*b*c,mul_ne_zero (mul_ne_zero pa pb) pc,((fa.mul fb).mul fc).mono (by omega),
    fun j => ?_,fun j => ?_⟩
  · fin_cases j
    · exact ((fb.mul fc).mul fx).mono (by omega)
    · exact ((fa.mul fc).mul fy).mono (by omega)
    · exact ((fa.mul fb).mul fz).mono (by omega)
  · fin_cases j
    · change b*c*x ≡ a*b*c*U 0 [ZMOD _]
      rw [show a*b*c*U 0=b*c*(a*U 0) by ring]
      exact xa.mul_left _
    · change a*c*y ≡ a*b*c*U 1 [ZMOD _]
      rw [show a*b*c*U 1=a*c*(b*U 1) by ring]
      exact yb.mul_left _
    · change a*b*z ≡ a*b*c*U 2 [ZMOD _]
      rw [mul_assoc (a*b) c]
      exact zc.mul_left _


theorem Lift.linear (e : Lift q h X A D) (b : Box 2 i v) (g : Fit 2 k t)
    (z : (q:ℤ) ∣ dot v X-t) (s : max (i+h+2) (h+k)+1 < j) (lo : 2^j ≤ q) : dot v A=D*t := by
  apply sub_eq_zero.mp
  apply zero ((b.dot e.fa).sub (e.fd.mul g)) s lo
  have w := (e.near.dot v).symm.dvd
  rw [pow_one,MeshContact.dot_scale] at w
  simpa only [mul_sub,sub_add_sub_cancel] using dvd_add w (dvd_mul_of_dvd_right z D)

theorem Lift.level (e : Lift q h X A D) (y : Fit 2 h n)
    (z : cube X ≡ n [ZMOD (q:ℤ)^1]) (s : 4*h+4 < j) (lo : 2^j ≤ q) : cube A=n*D^3 := by
  have b := e.near.cube
  rw [Stride.cube_scale] at b
  apply sub_eq_zero.mp
  apply zero (e.fa.cube.sub (y.mul (e.fd.pow 3))) (by omega) lo
  rw [mul_comm n,← pow_one (q:ℤ)]
  exact (b.trans (z.mul_left _)).symm.dvd

#print axioms Data.lift
#print axioms Lift.linear
#print axioms Lift.level
end
end Rim

end ThreeCubesResearch.QC
