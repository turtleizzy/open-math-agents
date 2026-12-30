import Dec30SCritAnchor

/-! On a single prime support, the last modulus divides the target prime
power. Only the quotient is charged when transferring the first observation. -/
namespace ThreeCubesResearch.SCrit.Window
open Stride FX.Mesh DyadicCount RootBarrier SumOfThreeCubes Filter
open QC QC.Return QC.Band QC.Rim QC.Leap QC.Surge
variable {n K : ℤ} {T : ℕ → Vec} {S : Finset ℕ} {U V W X : Vec}
  {m p q a b c d h i j r s : ℕ}


theorem supported_divisor (g : Supported {p} r) (h : r ≤ p^i) : r ∣ p^i := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro t j hp v
  by_cases z : j = 0
  · simp [z]
  have k := Finset.mem_singleton.mp (g.cover t hp ((dvd_pow_self _ z).trans v))
  subst t
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp.one_lt).mp
    ((Nat.le_of_dvd g.pos v).trans h))

set_option exponentiation.threshold 600 in
theorem factor_depth (e : Leap.Frame n T {p} d b 100 h r W)
    (u : Scale p a b 225) :
    ∃ m, p^(depth (225*a) a) = r*m ∧ Supported {p} m ∧ m ≤ 2^(301*b) := by
  let j := depth (225*a) a
  have y : r ≤ p^j := by
    have l := Nat.pow_le_pow_left u.low 500
    rw [← pow_mul,← pow_mul] at l
    apply e.high.trans
    rw [show j = a*500 by unfold j depth;omega]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans l
  obtain ⟨m,t⟩ := supported_divisor e.last.test.support y
  have w := power_support (S:={p}) u.hp (by simp) j
  refine ⟨m,t,w.down (show m ∣ p^j by rw [t];exact dvd_mul_left ..),?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (100*b+100*b))
  apply (Nat.mul_le_mul_right m e.low).trans
  rw [← t,← pow_add]
  exact u.top.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem transfer (e : Leap.Frame n T {p} d b 100 h r W)
    (u : Scale p a b 225) :
    dot (n • W) (atDepth T p (depth (225*a) a)) = dot (n • W) (T r) := by
  obtain ⟨m,t,w,y⟩ := factor_depth e u
  have l := e.small
  have k := e.initial
  have b0 := e.ready.pos
  unfold atDepth
  rw [t]
  exact e.last.test.move e.laws w e.low y (by omega)

theorem away (e : Leap.Frame n T {p} d b 100 h r W) (u : Scale p a b 225)
    (l : start (225*a) a ≤ j) (z : Thin T p j V) :
    cross (n • W) V ≠ 0 := by
  have t : Scale p a b 100 :=
    ⟨u.hp,u.pos,u.le,u.low,fun c v => u.high c (by omega)⟩
  exact e.apart (by simp) t (by unfold start at *;omega) z

theorem long_relation (e : Leap.Frame n T {p} d b 100 h r W)
    (b0 : Start n T {p} 225 b) (x : Signal T {p} b q V) (y : Signal T {p} (b^2) m U) :
    (p:ℤ)^(2*limit (225*b) b) ∣
      polar (cross (n • W) V) (atDepth T p (2*limit (225*b) b)) := by
  have z := (e.ready.flat e.left (x.pair b0).1 (y.late b0)).1
  have bp := pow_pos e.ready.pos 2
  obtain ⟨D,w,g⟩ := y.down e.laws.row bp
  have t : mass {p}*(2*limit (225*b) b) ≤ 2*b^2 := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ b0.ready.cost_le
  obtain ⟨r,hr,k⟩ := late_prime (j:=2*limit (225*b) b)
    e.laws.row e.ready.active w z (by omega) g
  rwa [Finset.mem_singleton.mp hr] at k

#print axioms supported_divisor
#print axioms factor_depth
#print axioms transfer
#print axioms away
#print axioms long_relation

end ThreeCubesResearch.SCrit.Window
