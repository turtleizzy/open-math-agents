import Dec30QCLeapPrime

/-! Violations in two successive test ranges would force the excluded rational tangency. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem Frame.axis (e : Frame n T S d b k h r W) (x : Test T S k b q V)
    (y : Test T S k (b^2) g U) : ∃ p a, Axis n T p b a (k*a) r q (n • W) V := by
  obtain ⟨p,m,t⟩ := e.prime x y
  have f := e.ready.active
  obtain ⟨a,u⟩ := scale (f p m).1 (mass_bound f m) e.ready.pos e.ready.ratio
  have e0 := e.ready
  have b0 := e0.pos
  have l := e.initial
  have s := e.small
  have tg : p^(limit (k*a) a) ≤ 2^(b^3) :=
    (Nat.pow_le_pow_right u.hp.pos (e0.inner u)).trans (e0.height m)
  have top : Fit p ((4*k+4)*a) (dot V (T q)) := by
    apply u.embed (x.obs.value e.laws)
    rw [show (4*k+4)*b=4*(k*b)+4*b by ring]
    omega
  rw [show (4*k+4)*a=4*(k*a)+4*a by ring] at top
  refine ⟨p,a,u.pos,u.hp,e0.guards p m a u.low,Nat.lt_two_pow_self.trans_le u.low,
    e0.cost_log u,tg,e.left,x.wave e0,e0.flat,e.pair x,
    fun i => u.base (e.last.test.box i) (by omega),fun i => u.into (x.obs.box i),
    u.base e.laws.val (by omega),u.base (e.last.test.value e.laws) (by omega),
    top,e.congr m u,propagate e.laws.row u.hp t (e0.inner u),?_⟩
  exact fun j v w _ c => e.apart m u w c

theorem Frame.gap (e : Frame n T S d b k h r W) : Gap T S k b ∨ Gap T S k (b^2) := by
  by_contra! bad
  obtain ⟨q,V,x⟩ := test bad.1
  obtain ⟨g,U,y⟩ := test bad.2
  obtain ⟨p,a,z⟩ := e.axis x y
  exact e.block x z.tangent

#print axioms Frame.axis
#print axioms Frame.gap
end
end Leap

end ThreeCubesResearch.QC
