import Mathlib.Tactic.Ring

/-! Kronecker substitution for bivariate integer polynomial identities.
The mass bound makes every zero of the encoded integer a polynomial identity. -/
namespace ThreeCubesResearch.QC

namespace Pack

structure Mono where
  p : ℕ
  q : ℕ
  c : ℤ

variable {R : Type*} [CommRing R]

def wt (D : ℕ) (s : Mono) : ℕ := s.p + D*s.q

def mass (l : List Mono) : ℕ := (l.map fun s => s.c.natAbs).sum

def bound (l : List Mono) (d : ℕ) : Prop := ∀ s ∈ l, s.p ≤ d

def eval (l : List Mono) (m x : R) : R :=
  (l.map fun s => (s.c : R) * m^s.p * x^s.q).sum

def digit (D i : ℕ) (l : List Mono) : ℤ :=
  (l.map fun s => if wt D s = i then s.c else 0).sum

def tail (B D i : ℕ) (l : List Mono) : ℤ :=
  (l.map fun s => if i ≤ wt D s then s.c * (B : ℤ)^(wt D s-i) else 0).sum

def decode (D : ℕ) (l : List Mono) (f : ℕ → R) : R :=
  (l.map fun s => (s.c : R) * f (wt D s)).sum

theorem digit_le (D i : ℕ) (l : List Mono) :
    (digit D i l).natAbs ≤ mass l := by
  induction l with
  | nil => simp [digit, mass]
  | cons a l ih =>
    change (digit D i l).natAbs ≤ mass l at ih
    simp only [digit, mass, List.map_cons, List.sum_cons] at ih ⊢
    apply le_trans (Int.natAbs_add_le _ _)
    exact Nat.add_le_add (by split <;> simp) ih

theorem tail_step (B D i : ℕ) (l : List Mono) :
    tail B D i l = digit D i l + (B : ℤ) * tail B D (i+1) l := by
  induction l with
  | nil => simp [tail, digit]
  | cons a l ih =>
    have hr : (if i ≤ wt D a then a.c * (B:ℤ) ^ (wt D a-i) else 0) =
        (if wt D a = i then a.c else 0) +
        (B:ℤ)*(if i+1 ≤ wt D a then a.c * (B:ℤ) ^ (wt D a-(i+1)) else 0) := by
      by_cases h : i+1 ≤ wt D a
      · rw [if_pos (by omega), if_neg (by omega), if_pos h,
          show wt D a-i = wt D a-(i+1)+1 by omega, pow_succ]
        ring
      by_cases he : wt D a = i
      · simp [he]
      · rw [if_neg (by omega), if_neg he, if_neg h]
        ring
    simp only [tail, digit, List.map_cons, List.sum_cons] at ih ⊢
    rw [hr, ih]
    ring

theorem tail_start (B D : ℕ) (l : List Mono) :
    tail B D 0 l = eval l (B : ℤ) ((B : ℤ)^D) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [tail, eval, List.map_cons, List.sum_cons, Nat.zero_le,
      if_true, Nat.sub_zero, Int.cast_id] at ih ⊢
    rw [ih, wt, pow_add, pow_mul]
    ring

theorem digits_zero {B D : ℕ} {l : List Mono}
    (h : eval l (B : ℤ) ((B : ℤ)^D) = 0) (hm : mass l < B) (i : ℕ) :
    digit D i l = 0 := by
  have hstep : ∀ j, tail B D j l = 0 → digit D j l = 0 ∧ tail B D (j+1) l = 0 := by
    intro j hj
    rw [tail_step] at hj
    have hdiv : (B : ℤ) ∣ digit D j l := by
      refine ⟨-tail B D (j+1) l, ?_⟩
      rw [mul_neg]
      omega
    have hd := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
      (by rw [Int.natAbs_natCast]; exact lt_of_le_of_lt (digit_le D j l) hm)
    rw [hd, zero_add] at hj
    have hb : (B : ℤ) ≠ 0 := by omega
    exact ⟨hd, (Int.mul_eq_zero.mp hj).resolve_left hb⟩
  have hi : tail B D i l = 0 := by
    induction i with
    | zero => rwa [tail_start]
    | succ j ih => exact (hstep j ih).2
  exact (hstep i hi).1

theorem peel (D i : ℕ) (l : List Mono) (f : ℕ → R) :
    decode D l f = (digit D i l : R) * f i +
      decode D l (fun j => if j = i then 0 else f j) := by
  induction l with
  | nil => simp [decode, digit]
  | cons a l ih =>
    simp only [decode, digit, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Int.cast_add]
    by_cases he : wt D a = i
    · rw [he, if_pos rfl, if_pos rfl]
      ring
    · rw [if_neg he, if_neg he, Int.cast_zero]
      ring

theorem decode_zero (D : ℕ) (l : List Mono) (f : ℕ → R)
    (h : ∀ i, digit D i l = 0 ∨ f i = 0) : decode D l f = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [peel D (wt D a)]
    have hz : (digit D (wt D a) (a::l) : R) * f (wt D a) = 0 := by
      rcases h (wt D a) with hd | hf
      · rw [hd, Int.cast_zero, zero_mul]
      · rw [hf, mul_zero]
    rw [hz, zero_add]
    let g := fun j => if j = wt D a then (0:R) else f j
    have hg : ∀ i, digit D i l = 0 ∨ g i = 0 := by
      intro i
      by_cases he : i = wt D a
      · exact Or.inr (if_pos he)
      · simpa [g, he, digit, Ne.symm he] using h i
    change (a.c : R)*g (wt D a) + decode D l g = 0
    rw [ih g hg, show g (wt D a) = 0 from if_pos rfl, mul_zero, zero_add]

theorem from_packed {l : List Mono} {B D d : ℕ}
    (hd : bound l d) (hw : d < D) (hm : mass l < B)
    (he : eval l (B : ℤ) ((B : ℤ)^D) = 0) (m x : R) : eval l m x = 0 := by
  let f := fun i : ℕ => m^(i%D) * x^(i/D)
  suffices eval l m x = decode D l f by
    rw [this]
    exact decode_zero D l f (fun i => Or.inl (digits_zero he hm i))
  unfold eval decode
  congr 1
  apply List.map_congr_left
  intro a ha
  have hp : a.p < D := lt_of_le_of_lt (hd a ha) hw
  unfold f wt
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hp, Nat.zero_add, mul_assoc]

#print axioms from_packed

end Pack

end ThreeCubesResearch.QC
