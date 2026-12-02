import FirstPathGridData

/-! Exact gcd checks at all integer grid nodes for the fourteen first paths. -/
namespace ThreeCubesResearch.FirstPathGridData
set_option maxRecDepth 500000
set_option maxHeartbeats 10000000

def chunk (j : Fin 14) (k : ℕ) : Prop :=
  ∀ i : Fin 32, check j ((k*32+i.val)%(bound j+1))
instance (j : Fin 14) (k : ℕ) : Decidable (chunk j k) := by unfold chunk; infer_instance

theorem checked_0_0 : chunk 0 0 := by decide +kernel
theorem checked_2_0 : chunk 2 0 := by decide +kernel
theorem checked_4_0 : chunk 4 0 := by decide +kernel
theorem checked_5_0 : chunk 5 0 := by decide +kernel
theorem checked_5_1 : chunk 5 1 := by decide +kernel
theorem checked_5_2 : chunk 5 2 := by decide +kernel
theorem checked_5_3 : chunk 5 3 := by decide +kernel
theorem checked_6_0 : chunk 6 0 := by decide +kernel
theorem checked_6_1 : chunk 6 1 := by decide +kernel
theorem checked_6_2 : chunk 6 2 := by decide +kernel
theorem checked_6_3 : chunk 6 3 := by decide +kernel
theorem checked_6_4 : chunk 6 4 := by decide +kernel
theorem checked_6_5 : chunk 6 5 := by decide +kernel
theorem checked_6_6 : chunk 6 6 := by decide +kernel
theorem checked_6_7 : chunk 6 7 := by decide +kernel
theorem checked_6_8 : chunk 6 8 := by decide +kernel
theorem checked_6_9 : chunk 6 9 := by decide +kernel
theorem checked_6_10 : chunk 6 10 := by decide +kernel
theorem checked_6_11 : chunk 6 11 := by decide +kernel
theorem checked_6_12 : chunk 6 12 := by decide +kernel
theorem checked_6_13 : chunk 6 13 := by decide +kernel
theorem checked_6_14 : chunk 6 14 := by decide +kernel
theorem checked_6_15 : chunk 6 15 := by decide +kernel
theorem checked_6_16 : chunk 6 16 := by decide +kernel
theorem checked_6_17 : chunk 6 17 := by decide +kernel
theorem checked_6_18 : chunk 6 18 := by decide +kernel
theorem checked_6_19 : chunk 6 19 := by decide +kernel
theorem checked_6_20 : chunk 6 20 := by decide +kernel
theorem checked_6_21 : chunk 6 21 := by decide +kernel
theorem checked_6_22 : chunk 6 22 := by decide +kernel
theorem checked_6_23 : chunk 6 23 := by decide +kernel
theorem checked_6_24 : chunk 6 24 := by decide +kernel
theorem checked_6_25 : chunk 6 25 := by decide +kernel
theorem checked_6_26 : chunk 6 26 := by decide +kernel
theorem checked_7_0 : chunk 7 0 := by decide +kernel
theorem checked_7_1 : chunk 7 1 := by decide +kernel
theorem checked_7_2 : chunk 7 2 := by decide +kernel
theorem checked_8_0 : chunk 8 0 := by decide +kernel
theorem checked_8_1 : chunk 8 1 := by decide +kernel
theorem checked_8_2 : chunk 8 2 := by decide +kernel
theorem checked_9_0 : chunk 9 0 := by decide +kernel
theorem checked_9_1 : chunk 9 1 := by decide +kernel
theorem checked_9_2 : chunk 9 2 := by decide +kernel
theorem checked_10_0 : chunk 10 0 := by decide +kernel
theorem checked_11_0 : chunk 11 0 := by decide +kernel
theorem checked_11_1 : chunk 11 1 := by decide +kernel
theorem checked_11_2 : chunk 11 2 := by decide +kernel
theorem checked_11_3 : chunk 11 3 := by decide +kernel
theorem checked_12_0 : chunk 12 0 := by decide +kernel
theorem checked_12_1 : chunk 12 1 := by decide +kernel
theorem checked_12_2 : chunk 12 2 := by decide +kernel
theorem checked_12_3 : chunk 12 3 := by decide +kernel
theorem checked_12_4 : chunk 12 4 := by decide +kernel
theorem checked_12_5 : chunk 12 5 := by decide +kernel
theorem checked_12_6 : chunk 12 6 := by decide +kernel
theorem checked_12_7 : chunk 12 7 := by decide +kernel
theorem checked_12_8 : chunk 12 8 := by decide +kernel
theorem checked_12_9 : chunk 12 9 := by decide +kernel
theorem checked_12_10 : chunk 12 10 := by decide +kernel
theorem checked_12_11 : chunk 12 11 := by decide +kernel
theorem checked_12_12 : chunk 12 12 := by decide +kernel
theorem checked_12_13 : chunk 12 13 := by decide +kernel
theorem checked_12_14 : chunk 12 14 := by decide +kernel
theorem checked_12_15 : chunk 12 15 := by decide +kernel
theorem checked_12_16 : chunk 12 16 := by decide +kernel
theorem checked_12_17 : chunk 12 17 := by decide +kernel
theorem checked_12_18 : chunk 12 18 := by decide +kernel
theorem checked_12_19 : chunk 12 19 := by decide +kernel
theorem checked_12_20 : chunk 12 20 := by decide +kernel
theorem checked_12_21 : chunk 12 21 := by decide +kernel
theorem checked_12_22 : chunk 12 22 := by decide +kernel
theorem checked_12_23 : chunk 12 23 := by decide +kernel
theorem checked_12_24 : chunk 12 24 := by decide +kernel
theorem checked_12_25 : chunk 12 25 := by decide +kernel
theorem checked_12_26 : chunk 12 26 := by decide +kernel
theorem checked_13_0 : chunk 13 0 := by decide +kernel
theorem checked_13_1 : chunk 13 1 := by decide +kernel
theorem checked_13_2 : chunk 13 2 := by decide +kernel
theorem checked_13_3 : chunk 13 3 := by decide +kernel
end ThreeCubesResearch.FirstPathGridData
