import Dec26HQPadic
import Dec28EBThree
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace ThreeCubesResearch.QuadraticContact

local notation "v" => padicValRat 3
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

structure E (x : ℚ) (i : ℤ) : Prop where
  ne : x≠0
  ord : v x=i

def H (x : ℚ) (i : ℤ) : Prop := x=0 ∨ i≤v x

variable {x y : ℚ} {i j k : ℤ}

theorem order (h : x≠0) : E x (v x) := ⟨h,rfl⟩

theorem E.same (h : E x i) (g : E x j) : i=j := h.ord.symm.trans g.ord

theorem E.shift (h : E x i) (g : i=j) : E x j := g ▸ h

theorem E.high (h : E x i) : H x i := Or.inr h.ord.ge

theorem H.lower (h : H x i) (le : j ≤ i) : H x j := h.imp_right (le.trans ·)

theorem E.lower (h : E x i) (le : j ≤ i) : H x j := h.high.lower le

theorem E.full (h : E x i) (g : H x j) : j ≤ i := (g.resolve_left h.ne).trans h.ord.le

theorem E.mul (h : E x i) (g : E y j) : E (x*y) (i+j) :=
  ⟨mul_ne_zero h.ne g.ne, by rw [padicValRat.mul h.ne g.ne,h.ord,g.ord]⟩

theorem E.div (h : E x i) (g : E y j) : E (x/y) (i-j) :=
  ⟨div_ne_zero h.ne g.ne, by rw [padicValRat.div h.ne g.ne,h.ord,g.ord]⟩

theorem E.pow (h : E x i) (r : ℕ) : E (x^r) (r*i) :=
  ⟨pow_ne_zero r h.ne, by rw [padicValRat.pow,h.ord]⟩

theorem E.neg (h : E x i) : E (-x) i :=
  ⟨neg_ne_zero.mpr h.ne, by rw [padicValRat.neg,h.ord]⟩

theorem H.mul (h : H x i) (g : H y j) : H (x*y) (i+j) := by
  by_cases a : x=0
  · exact Or.inl (by simp [a])
  by_cases b : y=0
  · exact Or.inl (by simp [b])
  exact Or.inr (by rw [padicValRat.mul a b];exact add_le_add (h.resolve_left a) (g.resolve_left b))

theorem H.div (h : H x i) (g : E y j) : H (x/y) (i-j) := by
  by_cases a : x=0
  · exact Or.inl (by simp [a])
  exact ((order a).div g).lower (sub_le_sub (h.resolve_left a) le_rfl)

theorem H.pow (h : H x i) (r : ℕ) : H (x^r) (r*i) := by
  by_cases a : x=0
  · subst x
    cases r with
    | zero => right;simp
    | succ r => left;simp
  exact ((order a).pow r).lower (mul_le_mul_of_nonneg_left (h.resolve_left a) (Int.natCast_nonneg r))

theorem H.neg (h : H x i) : H (-x) i := by simpa [H,padicValRat.neg] using h

theorem H.add (h : H x i) (g : H y i) : H (x+y) i := by
  by_cases a : x=0
  · simpa [a] using g
  by_cases b : y=0
  · simpa [b] using h
  by_cases c : x+y=0
  · exact Or.inl c
  exact Or.inr ((le_min (h.resolve_left a) (g.resolve_left b)).trans
    (padicValRat.min_le_padicValRat_add c))

theorem H.sub (h : H x i) (g : H y i) : H (x-y) i := by rw [sub_eq_add_neg];exact h.add g.neg

theorem E.plus (h : E x i) (g : H y j) (lt : i<j) : E (x+y) i := by
  by_cases z : y=0
  · simpa only [z,add_zero] using h
  have l : v x < v y := h.ord.trans_lt (lt.trans_le (g.resolve_left z))
  obtain ⟨n,e⟩ := QuarticTrace.different h.ne z l.ne
  exact ⟨n,e.trans ((min_eq_left l.le).trans h.ord)⟩

theorem E.after (h : E y j) (g : H x i) (lt : j < i) : E (x+y) j := by
  rw [add_comm]
  exact h.plus g lt

theorem E.minus (h : E x i) (g : H y j) (lt : i<j) : E (x-y) i := by rw [sub_eq_add_neg];exact h.plus g.neg lt

theorem E.fromSub (h : E (x-y) i) (g : H y j) (lt : i<j) : E x i := by
  simpa only [sub_add_cancel] using h.plus g lt

theorem E.ofEq {z : ℚ} (h : E x i) (q : x=z) : E z i := q ▸ h

theorem H.ofEq {z : ℚ} (h : H x i) (q : x=z) : H z i := q ▸ h

#print axioms E.plus

end ThreeCubesResearch.QuadraticContact
