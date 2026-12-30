import Dec30QCLeapSeparate

/-! The prime axis is chosen from the far observation, and the first charge transfers past twice the second height exponent. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem Frame.prime (e : Frame n T S d b k h r W) (x : Test T S k b q V)
    (y : Test T S k (b^2) g U) :
    ∃ p ∈ S, (p:ℤ)^(limit (k*b) b) ∣
      polar (cross (n • W) V) (atDepth T p (limit (k*b) b)) := by
  have z := (e.ready.flat e.left (x.wave e.ready) (y.late e.ready)).1
  have b0 := pow_pos e.ready.pos 2
  have w := e.ready.cost_le
  exact late_prime e.laws.row e.ready.active y.obs z (by omega) y.low

theorem Scale.top (u : Scale p a b k) :
    p^(depth (k*a) a) ≤ 2^(2*(k*b)+51*b) := by
  have v := u.high (2*k+50) (by omega)
  unfold depth
  rwa [show (2*k+50)*a=2*(k*a)+50*a by ring,
    show (2*k+50+1)*b=2*(k*b)+51*b by ring] at v

theorem Frame.congr (e : Frame n T S d b k h r W) (m : p ∈ S) (u : Scale p a b k) :
    dot (n • W) (atDepth T p (depth (k*a) a)) ≡ dot (n • W) (T r)
      [ZMOD (p:ℤ)^(depth (k*a) a)] := by
  let j := depth (k*a) a
  have y := e.small
  have d0 := e.initial
  have b0 := e.ready.pos
  have l := e.last.test.move e.laws (power_support u.hp m _) e.low u.top (by omega)
  have w : Near p j (T (r*p^j)) (atDepth T p j) := by
    apply Near.of_dvd
    intro i
    rw [← Nat.cast_pow]
    exact e.laws.row.compatible _ _ (pow_pos u.hp.pos _)
      (Nat.mul_pos e.last.test.pos (pow_pos u.hp.pos _)) (dvd_mul_left _ _) i
  have t := w.dot (n • W)
  unfold j at t
  rw [l] at t
  exact t.symm

#print axioms Frame.prime
#print axioms Frame.congr
end
end Leap

end ThreeCubesResearch.QC
