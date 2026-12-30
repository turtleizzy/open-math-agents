import Dec30QCSurgeTrial

/-! The last modulus forces independence while a distant trial supplies a long primitive relation. -/
namespace ThreeCubesResearch.QC

namespace Surge
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem independent (e : Frame n T S d b k h r W) (x : Trial T S k b q V) :
    cross (n • W) V ≠ 0 := by
  intro t
  have h0 := e.last.bound e.laws.row x.obs t
  have low : 2^(k*b+110*b) ≤ r := by
    apply lower x.obs h0
    rw [show k*b+110*b+2*(k*b)=3*(k*b)+110*b by omega]
    exact x.low
  have g := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (low.trans e.high)
  have := e.ready.pos
  omega

theorem find_prime (e : Frame n T S d b k h r W) (x : Trial T S k b q V)
    (y : Trial T S k (b^2) g U) :
    ∃ p ∈ S, (p:ℤ)^(2*limit (k*b) b) ∣
      polar (cross (n • W) V) (atDepth T p (2*limit (k*b) b)) := by
  have z := (e.ready.flat e.left (x.wave e.ready) (y.late e.ready)).1
  have b0 := pow_pos e.ready.pos 2
  have w := e.ready.cost_le
  have w' : mass S*(2*limit (k*b) b) ≤ 2*b^2 := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ w
  exact late_prime e.laws.row e.ready.active y.obs z (by omega) y.low

theorem route (e : Frame n T S d b k h r W) (b0 : Start n T S k b)
    (x : Trial T S k b q V) (y : Trial T S k (b^2) g U) :
    ∃ p a, Route n T p b a (k*a) r q (n • W) V ∧
      p^(limit (k*a) a) ≤ 2^(ceiling S k b) := by
  obtain ⟨p,m,t⟩ := find_prime e x y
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

#print axioms independent
#print axioms find_prime
#print axioms route
end
end Surge

end ThreeCubesResearch.QC
