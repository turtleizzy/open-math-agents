import FirstPathGridLeaves

/-! Combine the bounded arithmetic checks without unfolding their proofs. -/

namespace ThreeCubesResearch.FirstPathGridData
set_option maxHeartbeats 1000000
set_option maxRecDepth 30000


private theorem chunks_0 : ∀ k : Fin 1, chunk 0 k.val :=
  Fin.cases checked_0_0  (fun z => Fin.elim0 z)

private theorem chunks_2 : ∀ k : Fin 1, chunk 2 k.val :=
  Fin.cases checked_2_0  (fun z => Fin.elim0 z)

private theorem chunks_4 : ∀ k : Fin 1, chunk 4 k.val :=
  Fin.cases checked_4_0  (fun z => Fin.elim0 z)

private theorem chunks_5 : ∀ k : Fin 4, chunk 5 k.val :=
  Fin.cases checked_5_0 <|
  Fin.cases checked_5_1 <|
  Fin.cases checked_5_2 <|
  Fin.cases checked_5_3  (fun z => Fin.elim0 z)

private theorem chunks_6 : ∀ k : Fin 27, chunk 6 k.val :=
  Fin.cases checked_6_0 <|
  Fin.cases checked_6_1 <|
  Fin.cases checked_6_2 <|
  Fin.cases checked_6_3 <|
  Fin.cases checked_6_4 <|
  Fin.cases checked_6_5 <|
  Fin.cases checked_6_6 <|
  Fin.cases checked_6_7 <|
  Fin.cases checked_6_8 <|
  Fin.cases checked_6_9 <|
  Fin.cases checked_6_10 <|
  Fin.cases checked_6_11 <|
  Fin.cases checked_6_12 <|
  Fin.cases checked_6_13 <|
  Fin.cases checked_6_14 <|
  Fin.cases checked_6_15 <|
  Fin.cases checked_6_16 <|
  Fin.cases checked_6_17 <|
  Fin.cases checked_6_18 <|
  Fin.cases checked_6_19 <|
  Fin.cases checked_6_20 <|
  Fin.cases checked_6_21 <|
  Fin.cases checked_6_22 <|
  Fin.cases checked_6_23 <|
  Fin.cases checked_6_24 <|
  Fin.cases checked_6_25 <|
  Fin.cases checked_6_26  (fun z => Fin.elim0 z)

private theorem chunks_7 : ∀ k : Fin 3, chunk 7 k.val :=
  Fin.cases checked_7_0 <|
  Fin.cases checked_7_1 <|
  Fin.cases checked_7_2  (fun z => Fin.elim0 z)

private theorem chunks_8 : ∀ k : Fin 3, chunk 8 k.val :=
  Fin.cases checked_8_0 <|
  Fin.cases checked_8_1 <|
  Fin.cases checked_8_2  (fun z => Fin.elim0 z)

private theorem chunks_9 : ∀ k : Fin 3, chunk 9 k.val :=
  Fin.cases checked_9_0 <|
  Fin.cases checked_9_1 <|
  Fin.cases checked_9_2  (fun z => Fin.elim0 z)

private theorem chunks_10 : ∀ k : Fin 1, chunk 10 k.val :=
  Fin.cases checked_10_0  (fun z => Fin.elim0 z)

private theorem chunks_11 : ∀ k : Fin 4, chunk 11 k.val :=
  Fin.cases checked_11_0 <|
  Fin.cases checked_11_1 <|
  Fin.cases checked_11_2 <|
  Fin.cases checked_11_3  (fun z => Fin.elim0 z)

private theorem chunks_12 : ∀ k : Fin 27, chunk 12 k.val :=
  Fin.cases checked_12_0 <|
  Fin.cases checked_12_1 <|
  Fin.cases checked_12_2 <|
  Fin.cases checked_12_3 <|
  Fin.cases checked_12_4 <|
  Fin.cases checked_12_5 <|
  Fin.cases checked_12_6 <|
  Fin.cases checked_12_7 <|
  Fin.cases checked_12_8 <|
  Fin.cases checked_12_9 <|
  Fin.cases checked_12_10 <|
  Fin.cases checked_12_11 <|
  Fin.cases checked_12_12 <|
  Fin.cases checked_12_13 <|
  Fin.cases checked_12_14 <|
  Fin.cases checked_12_15 <|
  Fin.cases checked_12_16 <|
  Fin.cases checked_12_17 <|
  Fin.cases checked_12_18 <|
  Fin.cases checked_12_19 <|
  Fin.cases checked_12_20 <|
  Fin.cases checked_12_21 <|
  Fin.cases checked_12_22 <|
  Fin.cases checked_12_23 <|
  Fin.cases checked_12_24 <|
  Fin.cases checked_12_25 <|
  Fin.cases checked_12_26  (fun z => Fin.elim0 z)

private theorem chunks_13 : ∀ k : Fin 4, chunk 13 k.val :=
  Fin.cases checked_13_0 <|
  Fin.cases checked_13_1 <|
  Fin.cases checked_13_2 <|
  Fin.cases checked_13_3  (fun z => Fin.elim0 z)
private theorem duplicate_1 : ∀ (k : Fin 1), chunk 1 k.val := by decide +kernel
private theorem duplicate_3 : ∀ (k : Fin 1), chunk 3 k.val := by decide +kernel

private theorem pieces : ∀ (j : Fin 14) (k : Fin (bound j/32+1)), chunk j k.val :=
  Fin.cases chunks_0 <|
  Fin.cases duplicate_1 <|
  Fin.cases chunks_2 <|
  Fin.cases duplicate_3 <|
  Fin.cases chunks_4 <|
  Fin.cases chunks_5 <|
  Fin.cases chunks_6 <|
  Fin.cases chunks_7 <|
  Fin.cases chunks_8 <|
  Fin.cases chunks_9 <|
  Fin.cases chunks_10 <|
  Fin.cases chunks_11 <|
  Fin.cases chunks_12 <|
  Fin.cases chunks_13  (fun z => Fin.elim0 z)

theorem all_nodes (j : Fin 14) (i : Fin (bound j+1)) : check j i.val := by
  let k : Fin (bound j/32+1) := ⟨i.val/32,by have := i.isLt; omega⟩
  let u : Fin 32 := ⟨i.val%32,Nat.mod_lt _ (by decide)⟩
  have e : (k.val*32+u.val)%(bound j+1)=i.val := by
    dsimp [k,u]
    rw [show i.val/32*32+i.val%32=i.val by omega,Nat.mod_eq_of_lt i.isLt]
  exact e ▸ pieces j k u

#print axioms all_nodes
end ThreeCubesResearch.FirstPathGridData
