import Dec30WTDyadic

/-! The total reciprocal height inside one box of pairs of integers. -/
namespace ThreeCubesResearch.WT

open Finset CubeDetect Monitor AP
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {M C ε : ℝ} {U T : Finset ℤ} {E W : ℤ → ℝ} {p k j : ℕ} {m : ℤ}

variable {i r s t a b : ℕ} {V : Finset (ℕ × ℕ)}

def box (x : ℕ × ℕ) := (Nat.log 2 x.1, Nat.log 2 x.2)
def Cells (V : Finset (ℕ × ℕ)) := ∀ x ∈ V, 0< x.1 ∧ 0< x.2

def block (i : ℕ) := Ico (2^i) (2^(i+1))

theorem block_card (i : ℕ) : (block i).card=2^i := by
  rw [block,Nat.card_Ico,pow_succ]
  omega

theorem in_block (h : 0< a) : a ∈ block (Nat.log 2 a) :=
  mem_Ico.mpr ⟨Nat.pow_log_le_self _ h.ne',Nat.lt_pow_succ_log_self (by decide) _⟩

theorem charge (h : 0< a) (l : 0< b) :
    2^(Nat.log 2 a+Nat.log 2 b)*slowly (Nat.log 2 a+Nat.log 2 b) ≤ height (a*b) := by
  have u : 2^(Nat.log 2 a+Nat.log 2 b) ≤ a*b := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ h.ne') (Nat.pow_log_le_self _ l.ne')
  have w := Nat.log_mono_right (b:=2) u
  rw [Nat.log_pow (by decide : 1<2)] at w
  exact Nat.mul_le_mul u (mono_slow w)

theorem one_box (h : Cells V) (i j : ℕ) :
    (∑ x ∈ V.filter (fun x => box x=(i,j)), (1:ℝ)/height (x.1*x.2)) ≤ 1/slowly (i+j) := by
  let T := V.filter (fun x => box x=(i,j))
  have sub : T ⊆ block i ×ˢ block j := by
    intro x t
    obtain ⟨e,u⟩ := mem_filter.mp t
    obtain ⟨l,k⟩ := h _ e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
    exact mem_product.mpr ⟨in_block l,in_block k⟩
  have c : T.card≤2^(i+j) := by
    have a := card_le_card sub
    rw [card_product,block_card,block_card,←pow_add] at a
    exact a
  let D := 2^(i+j)*slowly (i+j)
  have dp : 0< D := Nat.mul_pos (by positivity) (slowly_pos _)
  have e : (∑ x ∈ T, (1:ℝ)/height (x.1*x.2)) ≤ ∑ _x ∈ T, (1:ℝ)/D := by
    apply sum_le_sum
    intro x hx
    obtain ⟨k,u⟩ := mem_filter.mp hx
    obtain ⟨l,r⟩ := h _ k
    have y : D≤ height (x.1*x.2) := by
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj u
      exact charge l r
    exact one_div_le_one_div_of_le (by exact_mod_cast dp) (by exact_mod_cast y)
  apply e.trans
  rw [sum_const,nsmul_eq_mul]
  have z := slowly_pos (i+j)
  have q : (T.card:ℝ)≤2^(i+j) := by exact_mod_cast c
  unfold D
  push_cast
  apply le_trans (mul_le_mul_of_nonneg_right q (by positivity))
  field_simp
  exact le_rfl

#print axioms one_box
end

end ThreeCubesResearch.WT
