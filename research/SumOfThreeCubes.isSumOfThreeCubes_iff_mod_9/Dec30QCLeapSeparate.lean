import Dec30QCLeapFrame

/-! Maximality rules out the old direction at both the main observation and the pure prime run. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem Frame.pair (e : Frame n T S d b k h r W) (x : Test T S k b q V) :
    cross (n • W) V ≠ 0 := by
  intro t
  have h0 := e.last.bound e.laws.row x.obs t
  have low : 2^(k*b+110*b) ≤ r := by
    apply lower x.obs h0
    rw [show k*b+110*b+k*b=2*(k*b)+110*b by omega]
    exact x.low
  have g := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (low.trans e.high)
  have := e.ready.pos
  omega

theorem power_support (hp : p.Prime) (m : p ∈ S) (j : ℕ) : Supported S (p^j) := by
  refine ⟨pow_pos hp.pos j,?_⟩
  intro r y d
  rwa [(Nat.prime_dvd_prime_iff_eq y hp).mp (y.dvd_of_dvd_pow d)]

theorem Frame.apart (e : Frame n T S d b k h r W) (m : p ∈ S)
    (u : Scale p a b k) (l : start (k*a) a ≤ j) (v0 : Thin T p j v) :
    cross (n • W) v ≠ 0 := by
  intro z
  have x : Obs T S (p^j) (sz v).natAbs v :=
    ⟨power_support u.hp m _,v0.nz,v0.line,Local.bound Nat.prime_two v⟩
  have t := e.last.bound e.laws.row x z
  rw [Nat.cast_pow] at t
  have y : r ≤ p^(k*a+101*a) := by
    apply e.high.trans
    simpa only [add_mul,← pow_mul,mul_comm b (k+101),mul_comm a (k+101)] using
      Nat.pow_le_pow_left u.low (k+101)
  have y' : (r:ℤ) ≤ (p:ℤ)^(k*a+101*a) := by exact_mod_cast y
  have g := t.trans (mul_le_mul y' (v0.box u.hp).size (sz_nonneg _) (by positivity))
  rw [← pow_add] at g
  have t0 := (pow_le_pow_iff_right₀ (by exact_mod_cast u.hp.one_lt : (1:ℤ) < p)).mp g
  have p0 := u.pos
  have z0 := Nat.mul_le_mul_right a e.big
  unfold start at l
  omega

theorem Frame.block (e : Frame n T S d b k h r W) (x : Test T S k b q V) :
    ¬ Tangency n (dot (n • W) (T r)) (dot V (T q)) (n • W) V := by
  have s := e.small
  have b0 := e.ready.pos
  have y := e.initial
  exact conflict e.laws e.last.test x.obs e.low x.low e.high x.high y
    (by omega) (by omega) (by omega) (by omega) (e.pair x)

#print axioms Frame.pair
#print axioms Frame.apart
#print axioms Frame.block
end
end Leap

end ThreeCubesResearch.QC
