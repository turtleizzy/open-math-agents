import Dec30QCLeapProjection

/-! A second tangent on the line bounds the affine defect computed at the first center. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def Tangency (n t w : ℤ) (W V : Vec) :=
  ∃ P E, E ≠ 0 ∧ cube P=n*E^3 ∧ dot W P=E*t ∧ dot V P=E*w ∧ polar (cross W V) P=0

theorem perp (e : Rim.Center n t r h W X A D) (d : dot W v=0) :
    polar v A=0 := by
  change dot v (Grad A)=0
  apply (mul_eq_zero.mp (show t*dot v (Grad A)=0 from ?_)).resolve_left e.tn
  rw [← MeshContact.dot_scale,← e.grad,MeshContact.dot_scale,swap_dot,d,mul_zero]

theorem reverse_bound (e : Rim.Center n t r h W X A D) (nc : ∀ z : ℤ, z^3 ≠ n)
    (a : ∀ i, A i ≠ 0) (d : cross W V ≠ 0) (y : Tangency n t w W V)
    (s : 1000 ≤ L) (c : sz A ≤ L) :
    |D*w-dot V A| ≤ |cube A| * sz (cross (cross W V) A)*L^476 := by
  obtain ⟨P,E,en,l,b,m,u⟩ := y
  by_cases z : D • P=E • A
  · have k := congrArg (dot V) z
    rw [MeshContact.dot_scale,MeshContact.dot_scale,m] at k
    have g : D*w-dot V A=0 := by
      apply mul_left_cancel₀ en
      linear_combination k
    rw [g,abs_zero]
    have j := sz_nonneg (cross (cross W V) A)
    positivity
  let v := D • P-E • A
  have h : dot W v=0 := by
    rw [show dot W v=D*dot W P-E*dot W A by unfold v;simp [dot];ring,b,e.plane]
    ring
  have p : Chord n D E 1 A P v :=
    ⟨e.level,l,perp e h,by unfold v;rw [one_smul,add_comm,sub_add_cancel],
      e.lift.nz,en,by decide⟩
  exact (defect p nc (sub_ne_zero.mpr z) s c a m h d (perp e (vanishing W V)) u).2

theorem square_force (a : cube A=n*D^3) (b : polar (A-D • X) A=0)
    (c : (q:ℤ)^2 ∣ cube X-n) (g : dot (A-D • X) v=0) (l : Seven.parallel q v X)
    (nc : ∀ z : ℤ, z^3 ≠ n) (dn : D ≠ 0) (ma : Box 2 h A) (md : Fit 2 h D)
    (mv : Box 2 i v) (lo : 2^j ≤ q) (big : 35*h+26+2*i < j) : cross (Grad A) v=0 := by
  ext r
  have u := Rim.zero ((coefficients ma).mul
    (((md.pow 2).mul ((ma.grad.cross mv) r)).pow 2)) (by omega) lo (square_minors a b c g l r)
  have t := (mul_eq_zero.mp u).resolve_left (coeffs_ne nc dn a)
  have y := eq_zero_of_pow_eq_zero t
  exact (mul_eq_zero.mp y).resolve_left (pow_ne_zero _ dn)

#print axioms reverse_bound
#print axioms square_force
end
end Leap

end ThreeCubesResearch.QC
