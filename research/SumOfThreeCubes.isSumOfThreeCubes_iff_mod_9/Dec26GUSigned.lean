import Dec26GUSplit
import Mathlib.Data.ZMod.Basic

/-! The four signed tests for a pair, including local obstructions
to all rational preimages of the split map. -/

namespace ThreeCubesResearch.GUSigned

variable {K : Type*} [Field K]

def test (x y z t : K) : K := -3*(x+y)*t^3-3*z*t+x-y

def Closed (x y z : K) : Prop :=
  -3*(x+y) ≠ 0 ∧ ∀ t : K, test x y z t ≠ 0

def Pair (x y z : K) : Prop :=
  Closed x y z ∧ Closed x (-y) z ∧ Closed (-x) y z ∧ Closed (-x) (-y) z

def AllPairs (x y z : ℤ) : Prop :=
  Pair (x:ℚ) y z ∧ Pair (y:ℚ) z x ∧ Pair (z:ℚ) x y

theorem row_zero {x y z : ℤ} {b t : ℚ} (h : GUSplit.Row (-(x+y)) (x-y) z b t) :
    test (x:ℚ) y z (-t) = 0 := by
  obtain ⟨hz,hr⟩ := h
  push_cast at hz hr
  unfold test
  linear_combination hr + t*hz

theorem not_row {x y z : ℤ} (h : Pair (x:ℚ) y z) (b t : ℚ) :
    ¬ GUSplit.Row (-(x+y)) (x-y) z b t :=
  fun r => h.1.2 _ (row_zero r)

theorem scale {x y z c : K} (h : Closed x y z) (hc : c≠0) :
    Closed (c*x) (c*y) (c*z) := by
  constructor
  · rw [show -3*(c*x+c*y) = c*(-3*(x+y)) by ring]
    exact mul_ne_zero hc h.1
  intro t
  rw [show test (c*x) (c*y) (c*z) t = c*test x y z t by unfold test; ring]
  exact mul_ne_zero hc (h.2 t)

theorem pair_scale {x y z c : K} (h : Pair x y z) (hc : c≠0) :
    Pair (c*x) (c*y) (c*z) :=
  ⟨scale h.1 hc,by simpa only [mul_neg] using scale h.2.1 hc,
   by simpa only [mul_neg] using scale h.2.2.1 hc,
   by simpa only [mul_neg] using scale h.2.2.2 hc⟩

theorem local_closed {p : ℕ} [Fact p.Prime] {x y z : ℤ}
    (h : Closed (x : ZMod p) y z) : Closed (x:ℚ) y z := by
  have lead : -3*(x+y)≠0 := by
    intro zero
    apply h.1
    simpa using congrArg (fun k:ℤ => (k:ZMod p)) zero
  refine ⟨by exact_mod_cast lead, ?_⟩
  intro t ht
  have hd : (t.den : ℚ)≠0 := by exact_mod_cast t.den_ne_zero
  have e : -3*(x+y)*t.num^3-3*z*t.num*(t.den:ℤ)^2+(x-y)*(t.den:ℤ)^3 = 0 := by
    rw [←Rat.num_div_den t] at ht
    unfold test at ht
    field_simp at ht
    norm_cast at ht
    push_cast at ht
    linear_combination ht
  have eq : -3*((x:ZMod p)+y)*(t.num:ZMod p)^3-3*z*t.num*(t.den:ZMod p)^2+
      (x-y)*(t.den:ZMod p)^3 = 0 := by
    simpa using congrArg (fun k:ℤ => (k:ZMod p)) e
  by_cases hh : (t.den:ZMod p)=0
  · have hn : (t.num:ZMod p)≠0 := by
      intro h0
      obtain ⟨a,b,hb⟩ := t.isCoprime_num_den
      have comb : (a:ZMod p)*t.num + b*t.den = 1 := by
        simpa using congrArg (fun k:ℤ => (k:ZMod p)) hb
      simp [hh,h0] at comb
    apply mul_ne_zero h.1 (pow_ne_zero 3 hn)
    simpa [hh] using eq
  apply h.2 ((t.num:ZMod p)/t.den)
  unfold test
  field_simp
  linear_combination eq

theorem local_pair {p : ℕ} [Fact p.Prime] {x y z : ℤ}
    (h : Pair (x:ZMod p) y z) : Pair (x:ℚ) y z := by
  refine ⟨local_closed h.1,?_,?_,?_⟩
  · simpa only [Int.cast_neg] using
      local_closed (p:=p) (x:=x) (y:=-y) (z:=z) (by simpa using h.2.1)
  · simpa only [Int.cast_neg] using
      local_closed (p:=p) (x:=-x) (y:=y) (z:=z) (by simpa using h.2.2.1)
  · simpa only [Int.cast_neg] using
      local_closed (p:=p) (x:=-x) (y:=-y) (z:=z) (by simpa using h.2.2.2)

#print axioms row_zero
#print axioms local_pair
end ThreeCubesResearch.GUSigned
