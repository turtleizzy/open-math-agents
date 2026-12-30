import Dec30QCSwellTerminal

/-! Two prescribed quadratic intervals alone suffice around the tracking modulus. -/
namespace ThreeCubesResearch.QC

namespace Swell
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap Surge
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}
theorem bridge (e : Frame n T S d b k h r W) (b0 : Start n T S k b)
    (x : Trial T S k b q V) (g : 3 ≤ G) (w : 8*G ≤ b) (y : Trial T S b (G*(b+100)) i U) :
    ∃ p a, Route n T p b a (k*a) r q (n • W) V ∧
      p^(limit (k*a) a) ≤ 2^(ceiling S k b) := by
  obtain ⟨p,m,t⟩ := far_prime e x g w y
  have f := e.ready.active
  obtain ⟨a,u⟩ := scale (f p m).1 (mass_bound f m) e.ready.pos e.ready.ratio
  have e0 := e.ready
  have l := e.initial
  have s := e.small
  have tg : p^(limit (k*a) a) ≤ 2^(b^3) :=
    (Nat.pow_le_pow_right u.hp.pos (e0.inner u)).trans (e0.height m)
  have top : Fit p ((8*k+4)*a) (dot V (T q)) := by
    apply u.embed (x.obs.value e.laws)
    rw [show (8*k+4)*b=8*(k*b)+4*b by ring]
    omega
  rw [show (8*k+4)*a=8*(k*a)+4*a by ring] at top
  have sec : Box p (2*(k*a)) V := by
    rw [← mul_assoc]
    exact fun i => u.embed (x.obs.box i) (by rw [mul_assoc])
  refine ⟨p,a,⟨b0.three m u,u.hp,e0.guards p m a u.low,Nat.lt_two_pow_self.trans_le u.low,
    e0.cost_log u,tg,e.left,x.wave e0,e0.flat,independent e x,
    fun i => u.base (e.last.test.box i) (by omega),sec,
    u.base e.laws.val (by omega),u.base (e.last.test.value e.laws) (by omega),
    top,e.congr m u,propagate e.laws.row u.hp t (Nat.mul_le_mul_left _ (e0.inner u)),?_⟩,
    b0.top m u⟩
  exact fun j v w _ c => e.apart m u w c

theorem adjacent (e : Frame n T S d b k h r W) (b0 : Start n T S k b) :
    ∀ G : ℕ, 3 ≤ G → 8*G ≤ b → Trial T S k b q V → Wide T S G b := by
  intro G g i x
  by_contra bad
  obtain ⟨j,U,y⟩ := block bad le_rfl (by omega)
  obtain ⟨p,a,z,top⟩ := bridge e b0 x g i y
  have l := e.initial
  have t := e.small
  have m := e.ready.pos
  have w := e.last.test
  have sm : (2:ℤ)^(d+h) < r := by
    exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ))
      (by omega : d+h < k*b+100*b)).trans_le e.low
  have cf := (e.laws.basic _ _ _ w.support w.nz w.line w.box sm).leading
    (vanishing _ V) (independent e x)
  have A := b0.upper w e.low e.left (by omega) (by omega)
  have B := b0.upper x.obs x.low (x.wave e.ready) (by omega) (by omega)
  have K := ceil_low e.ready.active k b
  unfold limit at K
  exact b0.scope.no_touch A B ((w.box.cross x.obs.box).mono (by omega)) cf (z.tangent top)


#print axioms bridge
#print axioms adjacent
end
end Swell

end ThreeCubesResearch.QC
