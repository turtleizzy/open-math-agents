import Dec30QCRimLift

/-! The data determine an exact rational point with the prescribed plane and gradient direction. -/
namespace ThreeCubesResearch.QC

namespace Rim
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band
variable {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem Lift.grad (e : Lift q h X A D) (b : Box 2 h W) (y : Fit 2 h n) (g : Fit 2 h t)
    (z : Near q 1 (n • W) (t • Grad X)) (s : 4*h+1 < j) (lo : 2^j ≤ q) :
    (n*D^2) • W=t • Grad A := by
  ext i
  change n*D^2*W i=t*A i^2
  apply sub_eq_zero.mp
  apply zero (((y.mul (e.fd.pow 2)).mul (b i)).sub (g.mul ((e.fa i).pow 2))) (by omega) lo
  have u : A i ≡ D*X i [ZMOD (q:ℤ)^1] := e.near i
  have v : n*W i ≡ t*X i^2 [ZMOD (q:ℤ)^1] := z i
  have w : D^2*(n*W i) ≡ t*(D*X i)^2 [ZMOD (q:ℤ)^1] := by
    rw [mul_pow,mul_left_comm t]
    exact v.mul_left _
  rw [show n*D^2*W i=D^2*(n*W i) by ring,← pow_one (q:ℤ)]
  exact (w.trans ((u.pow 2).mul_left _).symm).symm.dvd

structure Center (n t : ℤ) (q h : ℕ) (W X A : Vec) (D : ℤ) : Prop where
  lift : Lift q h X A D
  level : cube A=n*D^3
  plane : dot W A=D*t
  grad : (n*D^2) • W=t • Grad A
  tn : t ≠ 0

theorem Data.center (e : Data n t q h W X) (p : 0 < h)
    (s : 250*h < j) (lo : 2^j ≤ q) (y : dot W X=t) :
    ∃ A D, Center n t q (60*h) W X A D := by
  obtain ⟨A,D,a⟩ := e.lift p (by omega) lo
  have w := e.hn.mono (by omega : h ≤ 60*h)
  exact ⟨A,D,a,a.level w e.level (by omega) lo,
    a.linear e.hw e.ht (by rw [y,sub_self];exact dvd_zero _) (by omega) lo,
    a.grad (e.hw.mono (by omega)) w (e.ht.mono (by omega)) e.match_grad (by omega) lo,
    e.tn (by omega) lo⟩

#print axioms Lift.grad
#print axioms Data.center
end
end Rim

end ThreeCubesResearch.QC
