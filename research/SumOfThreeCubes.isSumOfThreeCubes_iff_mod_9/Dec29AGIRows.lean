import Mathlib

/-! Algebra, local tables and rank summation for the rows and columns
of Dec29AGIRows.md. The analytic and arithmetic existence proofs are on paper. -/

namespace ThreeCubesResearch.AGI.Rows

set_option maxHeartbeats 1000000

section Algebra

variable {K : Type*} [Field K]

/-- The quadratic points and their trace and norm in the pair. -/
theorem pair [CharZero K] (n s z g δ w : K) (hw : w^2=δ)
    (h : 4*(n-z^3)-s^3=3*s*g^2*δ) :
    ((s+g*w)/2)^3+((s-g*w)/2)^3+z^3=n ∧
    (s+g*w)/2+(s-g*w)/2=s ∧
    (s+g*w)/2*((s-g*w)/2)=(s^2-g^2*δ)/4 := by
  refine ⟨?_,?_,?_⟩
  · linear_combination -h/4 + 3*s*g^2*hw/4
  · ring
  · linear_combination -g^2*hw/4

/-- Rational coordinates on the twist by δ of the row. -/
theorem row (n s z g δ : K) (h : 4*(n-z^3)-s^3=3*s*g^2*δ) :
    (36*δ^2*s^2*g)^2=(-12*δ*s*z)^3+432*s^3*(4*n-s^3)*δ^3 := by
  linear_combination -432*s^3*δ^3*h

/-- Rational coordinates on the twist by δ of the column. -/
theorem column (D s g δ : K) (hs : s ≠ 0) (h : 4*D-s^3=3*s*g^2*δ) :
    (36*δ^2*D*g/s)^2=(12*δ*D/s)^3-432*D^2*δ^3 := by
  field_simp
  linear_combination -432*D^2*δ^3*h

end Algebra

/-- The exponent dichotomy at a pole of the first row.
Here e is the valuation of 3s and A,B the pole orders of z,x. -/
theorem pole (e A B : ℤ) (he : e=0 ∨ e=1) (ha : 0<A) (h : 3*A+e=2*B) :
    ∃ k : ℤ, 0≤k ∧ A=2*k+e ∧ B=3*k+2*e ∧ A≤B := by
  refine ⟨A/2,?_⟩
  omega

def eps (n : ZMod 9) : ZMod 9 :=
  if n=1 ∨ n=3 ∨ n=7 then -1 else 1
def x0 (n : ZMod 9) : ZMod 9 :=
  if n=1 ∨ n=3 then 1 else if n=6 ∨ n=8 then -1 else 0

theorem levelNine :
    ∀ n : ZMod 9, n ≠ 4 → n ≠ 5 →
    n-x0 n^3-(eps n-x0 n)^3=1 ∨ n-x0 n^3-(eps n-x0 n)^3= -1 := by
  decide

def localSign (a b : ℤ) (e : Fin 6) : ℤ :=
  if e=0 then 1 else if e=2 ∨ e=4 then b else a

theorem switch (a b : ℤ) :
    localSign a b 2=b ∧ localSign a b 4=b ∧ localSign a b 0=1 := by
  simp [localSign]

/-- For e=0,3 one gets the factor a. Otherwise one gets a*b. -/
theorem twistRatio (a b : ℤ) (ha : a^2=1) (hb : b^2=1) (e : Fin 6) :
    localSign a b (e+3) =
    localSign a b e * a * (if e=0 ∨ e=3 then 1 else b) := by
  have aa : a=1 ∨ a= -1 := by
    have h : (a-1)*(a+1)=0 := by nlinarith
    rcases mul_eq_zero.mp h with h|h <;> omega
  have bb : b=1 ∨ b= -1 := by
    have h : (b-1)*(b+1)=0 := by nlinarith
    rcases mul_eq_zero.mp h with h|h <;> omega
  revert e
  rcases aa with rfl|rfl <;> rcases bb with rfl|rfl <;> decide

section Count

variable {α : Type*} [DecidableEq α]

private def toggle (a : α) (I : Finset α) : Finset α :=
  if a ∈ I then I.erase a else insert a I

private theorem toggleInvol (a : α) : Function.Involutive (toggle a) := by
  intro I
  by_cases h : a ∈ I
  · simp [toggle,h,Finset.insert_erase h]
  · simp [toggle,h]

private def base (H I : Finset α) : ℕ :=
  if (I ∩ H).card%2=0 then 1 else 0

private theorem toggleBase {a : α} {H : Finset α} (ha : a ∈ H) (I : Finset α) :
    base H I+base H (toggle a I)=1 := by
  unfold base toggle
  by_cases h : a ∈ I
  · have hh := Finset.mem_inter.mpr ⟨h,ha⟩
    have hp := Finset.card_pos.mpr ⟨a,hh⟩
    rw [if_pos h,Finset.erase_inter,Finset.card_erase_of_mem hh]
    split_ifs <;> omega
  · have hh : a ∉ I ∩ H := by simp [h]
    rw [if_neg h,Finset.insert_inter_of_mem ha,Finset.card_insert_of_notMem hh]
    split_ifs <;> omega

variable [Fintype α]

private theorem sumBase (H : Finset α) (h : H.Nonempty) :
    ∑ I, base H I=2^(Fintype.card α-1) := by
  obtain ⟨a,ha⟩ := h
  let e := (toggleInvol a).toPerm
  have he : ∑ I, base H I+∑ I, base H (e I) = 2^Fintype.card α := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _I : Finset α, (1 : ℕ) :=
        Finset.sum_congr rfl (fun I _ => toggleBase ha I)
      _ = _ := by simp [Fintype.card_finset]
  rw [Equiv.sum_comp e (base H)] at he
  have hp : Fintype.card α > 0 := Fintype.card_pos_iff.mpr ⟨a⟩
  have hpow : (2 : ℕ)^Fintype.card α=2^(Fintype.card α-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  omega

/-- H is the set of incident cells. The rank contribution of all
quadratic characters, including the trivial one, has this lower bound. -/
theorem totalRank (H : Finset α) (h : H.Nonempty) (r : Finset α → ℕ)
    (par : ∀ I, (I ∩ H).card%2=0 ↔ r I%2=1)
    (hit : ∀ a ∈ H, 0 < r {a}) :
    2^(Fintype.card α-1)+2*H.card ≤ ∑ I, r I := by
  let sing : α → Finset α := fun a => {a}
  let T := H.image sing
  have hcard : T.card = H.card := Finset.card_image_of_injective H (by
    intro a b
    simp [sing])
  have count : (∑ I, if I ∈ T then 2 else 0 : ℕ)=2*H.card := by
    rw [Fintype.sum_ite_mem T (fun _ => 2)]
    simp [hcard,mul_comm]
  rw [←sumBase H h,←count,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro I _
  unfold base
  by_cases hI : I ∈ T
  · rw [if_pos hI]
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hI
    have hcap : sing a ∩ H = {a} := by
      exact Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr ha)
    have hh := par (sing a)
    rw [hcap,Finset.card_singleton] at hh ⊢
    have hp : 0 < r (sing a) := hit a ha
    norm_num at hh ⊢
    omega
  · rw [if_neg hI]
    have hh := par I
    split_ifs <;> omega

end Count

#print axioms pair
#print axioms row
#print axioms column
#print axioms pole
#print axioms levelNine
#print axioms switch
#print axioms twistRatio
#print axioms totalRank

end ThreeCubesResearch.AGI.Rows
