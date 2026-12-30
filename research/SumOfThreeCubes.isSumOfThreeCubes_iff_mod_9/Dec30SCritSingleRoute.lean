import Dec30SCritSingleTransfer

/-! A projected run at parameter 225 applies to a first modulus at parameter 100.
The recovered rational tangency contradicts the joint rank and integrality tests. -/
namespace ThreeCubesResearch.SCrit.Window
open Stride FX.Mesh DyadicCount RootBarrier SumOfThreeCubes Filter
open QC QC.Return QC.Band QC.Rim QC.Leap QC.Surge
variable {n K : ℤ} {T : ℕ → Vec} {S : Finset ℕ} {U V W X : Vec}
  {m p q a b c d h i j r s : ℕ}


theorem Signal.row_box (x : Signal T S b q V) (e : Start n T S 225 b) :
    Box 2 (900*b) (T q) := by
  have t := e.scope.window.growth _ (x.pair e).2.low
  have w : ((b^2:ℕ):ℤ) ≤ (2:ℤ)^(2*b) := by exact_mod_cast e.log.le
  have h : (q:ℤ) ≤ (2:ℤ)^(670*b) := by exact_mod_cast x.high
  apply Box.of_size Nat.prime_two
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  apply t.trans
  apply (mul_le_mul w (pow_le_pow_left₀ (by positivity) h 4)
    (by positivity) (by positivity)).trans
  push_cast
  rw [← pow_mul,← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by decide) (by omega)

theorem Signal.charge (x : Signal T S b q V) (e : Start n T S 225 b)
    (u : Scale p a b 225) : Fit p (8*(225*a)+4*a) (dot V (T q)) := by
  have t := e.ready.pos
  rw [show 8*(225*a)+4*a=1804*a by omega]
  exact u.embed ((x.box t).dot (x.row_box e)) (by omega)

theorem build (e : Leap.Frame n T {p} d b 100 h r W)
    (b0 : Start n T {p} 225 b) (x : Signal T {p} b q V) (y : Signal T {p} (b^2) m U) :
    ∃ a, Surge.Route n T p b a (225*a) r q (n • W) V ∧
      p^(limit (225*a) a) ≤ 2^(ceiling {p} 225 b) := by
  have t := long_relation e b0 x y
  have e0 := b0.ready
  have f := e0.active
  have pm : p ∈ ({p} : Finset ℕ) := by simp
  obtain ⟨a,u⟩ := scale (f p pm).1 (mass_bound f pm) e0.pos e0.ratio
  have l := e.initial
  have s := e.small
  have tg : p^(limit (225*a) a) ≤ 2^(b^3) :=
    (Nat.pow_le_pow_right u.hp.pos (e0.inner u)).trans (e0.height pm)
  have sec : Box p (2*(225*a)) V := by
    rw [← mul_assoc]
    exact fun i => u.embed (x.box e0.pos i) (by omega)
  refine ⟨a,⟨b0.three pm u,u.hp,e0.guards p pm a u.low,Nat.lt_two_pow_self.trans_le u.low,
    e0.cost_log u,tg,e.left,(x.pair b0).1,e0.flat,independent e x,
    fun i => u.base (e.last.test.box i) (by omega),sec,
    u.base e.laws.val (by omega),u.base (e.last.test.value e.laws) (by omega),
    x.charge b0 u,?_,propagate e.laws.row u.hp t (Nat.mul_le_mul_left _ (e0.inner u)),?_⟩,
    b0.top pm u⟩
  · rw [transfer e u]
  exact fun j v w _ c => away e u w c

theorem impossible (e : Leap.Frame n T {p} d b 100 h r W)
    (b0 : Start n T {p} 225 b) (x : Signal T {p} b q V) (y : Signal T {p} (b^2) m U) :
    False := by
  obtain ⟨a,z,top⟩ := build e b0 x y
  have l := e.initial
  have t := e.small
  have bp := e.ready.pos
  have w := e.last.test
  have sm : (2:ℤ)^(d+h) < r := by
    exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ))
      (by omega : d+h < 100*b+100*b)).trans_le e.low
  have cf := (e.laws.basic _ _ _ w.support w.nz w.line w.box sm).leading
    (vanishing _ V) (independent e x)
  have A := b0.upper w e.low e.left (by omega) (by omega)
  have K := ceil_low e.ready.active 225 b
  unfold limit at K
  exact b0.scope.no_touch A (x.pair b0).2
    ((w.box.cross (x.box bp)).mono (by omega)) cf (z.tangent top)

#print axioms Signal.row_box
#print axioms Signal.charge
#print axioms build
#print axioms impossible

end ThreeCubesResearch.SCrit.Window
