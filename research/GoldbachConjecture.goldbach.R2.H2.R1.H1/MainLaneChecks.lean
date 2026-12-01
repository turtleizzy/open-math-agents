import MainLaneTable

/-! Packed score evaluation using a shared kernel-verified table of weights and coprime bases. -/
namespace OMA.GoldbachMainTerm
open Finset
set_option maxRecDepth 30000

def tableTerm (L N d : ℕ) : ℕ :=
  let B := 2^23
  let r := tableRow d
  if r.1=0 ∧ r.2.1=0 then 0 else
  if r.2.2=0 then r.2.1*ones B N else
  let off := L%d
  let k := (off+N)/d+1
  let mask := ((r.2.2*((B^(d*k)-1)/(B^d-1))) / B^off) % B^N
  r.1*mask+r.2.1*(ones B N-mask)

def tableCode (L N D : ℕ) : ℕ := ∑ d ∈ Icc 1 D, tableTerm L N d

def tableDebit (D : ℕ) : ℕ := ∑ d ∈ Icc 1 D, (tableRow d).2.1

def tableBudget (D : ℕ) : ℕ := ∑ d ∈ Icc 1 D, ((tableRow d).1+(tableRow d).2.1)

theorem table_code_eq {D : ℕ} (hd : D≤179) (L N : ℕ) :
    scoreCode (2^23) L N D = tableCode L N D := by
  unfold tableCode scoreCode
  apply sum_congr rfl
  intro d hm
  have hrow := table_row_correct ((mem_Icc.mp hm).2.trans hd)
  unfold tableTerm
  rw [hrow]
  dsimp only
  by_cases hz : gain d=0 ∧ debit d=0
  · simp [hz.1,hz.2]
  by_cases hb : coprimeBasis (2^23) d=0
  · simp only [if_neg hz, if_true, sliceMask, hb, zero_mul, Nat.zero_div, Nat.zero_mod,
      mul_zero, zero_add, Nat.sub_zero]
  · simp only [if_neg hz, if_neg hb, sliceMask]

theorem table_debit_eq {D : ℕ} (hd : D≤179) : debitSum D = tableDebit D := by
  unfold debitSum tableDebit
  exact sum_congr rfl (fun d hm => by rw [table_row_correct ((mem_Icc.mp hm).2.trans hd)])

theorem table_budget_eq {D : ℕ} (hd : D≤179) : budget D = tableBudget D := by
  unfold budget tableBudget
  exact sum_congr rfl (fun d hm => by rw [table_row_correct ((mem_Icc.mp hm).2.trans hd)])

theorem table_block (L N q D : ℕ) (hD : D≤179)
    (hqL : Nat.sqrt (Nat.sqrt (2*L)) = q)
    (hqU : Nat.sqrt (Nat.sqrt (2*(L+N-1))) = q)
    (hDL : Nat.sqrt (2*L/q) = D) (hDU : Nat.sqrt (2*(L+N-1)/q) = D)
    (hbudget : tableBudget D < 2^22)
    (hT : 160001+tableDebit D ≤ 2^22)
    (hguard : (tableCode L N D + (2^22-(160001+tableDebit D))*ones (2^23) N) &&&
      (2^22*ones (2^23) N) = 2^22*ones (2^23) N) :
    ∀ j, L≤j → j<L+N → mainStatement (2*j) := by
  apply main_block L N q D hqL hqU hDL hDU
  · rwa [table_budget_eq hD]
  · rwa [table_debit_eq hD]
  · rwa [table_code_eq hD,table_debit_eq hD]

end OMA.GoldbachMainTerm

#print axioms OMA.GoldbachMainTerm.table_block
