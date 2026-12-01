import WindowArithmetic

/-! Reflected arithmetic for the 500 even inputs in the two endpoint windows.
Regenerate with `generate_window_rows.py`. -/

namespace GoldbachFinite
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false

private theorem row50002_3 : onRange (rowCheck 50002 50502 3) 0 3 :=
  by decide +kernel
private theorem row50002_5 : onRange (rowCheck 50002 50502 5) 0 5 :=
  by decide +kernel
private theorem row50002_7 : onRange (rowCheck 50002 50502 7) 0 7 :=
  by decide +kernel
private theorem row50002_11 : onRange (rowCheck 50002 50502 11) 0 11 :=
  by decide +kernel
private theorem row50002_13 : onRange (rowCheck 50002 50502 13) 0 13 :=
  by decide +kernel
private theorem row50002_15 : onRange (rowCheck 50002 50502 15) 0 15 :=
  by decide +kernel
private theorem row50002_17 : onRange (rowCheck 50002 50502 17) 0 17 :=
  by decide +kernel
private theorem row50002_19 : onRange (rowCheck 50002 50502 19) 0 19 :=
  by decide +kernel
private theorem row50002_21 : onRange (rowCheck 50002 50502 21) 0 21 :=
  by decide +kernel
private theorem row50002_23 : onRange (rowCheck 50002 50502 23) 0 23 :=
  by decide +kernel
private theorem row50002_29 : onRange (rowCheck 50002 50502 29) 0 29 :=
  by decide +kernel
private theorem row50002_31 : onRange (rowCheck 50002 50502 31) 0 31 :=
  by decide +kernel
private theorem row50002_33 : onRange (rowCheck 50002 50502 33) 0 33 :=
  by decide +kernel
private theorem row50002_35 : onRange (rowCheck 50002 50502 35) 0 35 :=
  by decide +kernel
private theorem row50002_37 : onRange (rowCheck 50002 50502 37) 0 37 :=
  by decide +kernel
private theorem row50002_39 : onRange (rowCheck 50002 50502 39) 0 39 :=
  by decide +kernel
private theorem row50002_41 : onRange (rowCheck 50002 50502 41) 0 41 :=
  by decide +kernel
private theorem row50002_43 : onRange (rowCheck 50002 50502 43) 0 43 :=
  by decide +kernel
private theorem row50002_47 : onRange (rowCheck 50002 50502 47) 0 47 :=
  by decide +kernel
private theorem row50002_51 : onRange (rowCheck 50002 50502 51) 0 51 :=
  by decide +kernel
private theorem row50002_53 : onRange (rowCheck 50002 50502 53) 0 53 :=
  by decide +kernel
private theorem row50002_55 : onRange (rowCheck 50002 50502 55) 0 55 :=
  by decide +kernel
private theorem row50002_57 : onRange (rowCheck 50002 50502 57) 0 57 :=
  by decide +kernel
private theorem row50002_59 : onRange (rowCheck 50002 50502 59) 0 59 :=
  by decide +kernel

private theorem capsOK50002 : ∀ d ∈ windowModuli, ∀ a < d, rowCheck 50002 50502 d a := by
  intro d hd a ha
  simp only [windowModuli,mem_insert,mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact onRange_of_mem row50002_3 (Nat.zero_le _) ha
  · exact onRange_of_mem row50002_5 (Nat.zero_le _) ha
  · exact onRange_of_mem row50002_7 (Nat.zero_le _) ha
  · exact onRange_of_mem row50002_11 (Nat.zero_le _) ha
  · exact onRange_of_mem row50002_13 (Nat.zero_le _) ha
  · exact onRange_of_mem row50002_15 (Nat.zero_le _) ha
  · exact onRange_of_mem row50002_17 (Nat.zero_le _) ha
  · exact onRange_of_mem row50002_19 (Nat.zero_le _) ha
  · exact onRange_of_mem row50002_21 (Nat.zero_le _) ha
  · exact onRange_of_mem row50002_23 (Nat.zero_le _) ha
  · exact onRange_of_mem row50002_29 (Nat.zero_le _) ha
  · exact onRange_of_mem row50002_31 (Nat.zero_le _) ha
  · exact onRange_of_mem row50002_33 (Nat.zero_le _) ha
  · exact onRange_of_mem row50002_35 (Nat.zero_le _) ha
  · exact onRange_of_mem row50002_37 (Nat.zero_le _) ha
  · exact onRange_of_mem row50002_39 (Nat.zero_le _) ha
  · exact onRange_of_mem row50002_41 (Nat.zero_le _) ha
  · exact onRange_of_mem row50002_43 (Nat.zero_le _) ha
  · exact onRange_of_mem row50002_47 (Nat.zero_le _) ha
  · exact onRange_of_mem row50002_51 (Nat.zero_le _) ha
  · exact onRange_of_mem row50002_53 (Nat.zero_le _) ha
  · exact onRange_of_mem row50002_55 (Nat.zero_le _) ha
  · exact onRange_of_mem row50002_57 (Nat.zero_le _) ha
  · exact onRange_of_mem row50002_59 (Nat.zero_le _) ha

private theorem budget50002_0 : onRange (budgetCheck 50002) 0 16 :=
  by decide +kernel
private theorem budget50002_16 : onRange (budgetCheck 50002) 16 16 :=
  by decide +kernel
private theorem budget50002_32 : onRange (budgetCheck 50002) 32 16 :=
  by decide +kernel
private theorem budget50002_48 : onRange (budgetCheck 50002) 48 16 :=
  by decide +kernel
private theorem budget50002_64 : onRange (budgetCheck 50002) 64 16 :=
  by decide +kernel
private theorem budget50002_80 : onRange (budgetCheck 50002) 80 16 :=
  by decide +kernel
private theorem budget50002_96 : onRange (budgetCheck 50002) 96 16 :=
  by decide +kernel
private theorem budget50002_112 : onRange (budgetCheck 50002) 112 16 :=
  by decide +kernel
private theorem budget50002_128 : onRange (budgetCheck 50002) 128 16 :=
  by decide +kernel
private theorem budget50002_144 : onRange (budgetCheck 50002) 144 16 :=
  by decide +kernel
private theorem budget50002_160 : onRange (budgetCheck 50002) 160 16 :=
  by decide +kernel
private theorem budget50002_176 : onRange (budgetCheck 50002) 176 16 :=
  by decide +kernel
private theorem budget50002_192 : onRange (budgetCheck 50002) 192 16 :=
  by decide +kernel
private theorem budget50002_208 : onRange (budgetCheck 50002) 208 16 :=
  by decide +kernel
private theorem budget50002_224 : onRange (budgetCheck 50002) 224 16 :=
  by decide +kernel
private theorem budget50002_240 : onRange (budgetCheck 50002) 240 11 :=
  by decide +kernel

private theorem budgets50002 {i : ℕ} (hi : i < 251) : budgetCheck 50002 i := by
  by_cases h0 : i < 16
  · exact onRange_of_mem budget50002_0 (by omega) (by omega)
  by_cases h16 : i < 32
  · exact onRange_of_mem budget50002_16 (by omega) (by omega)
  by_cases h32 : i < 48
  · exact onRange_of_mem budget50002_32 (by omega) (by omega)
  by_cases h48 : i < 64
  · exact onRange_of_mem budget50002_48 (by omega) (by omega)
  by_cases h64 : i < 80
  · exact onRange_of_mem budget50002_64 (by omega) (by omega)
  by_cases h80 : i < 96
  · exact onRange_of_mem budget50002_80 (by omega) (by omega)
  by_cases h96 : i < 112
  · exact onRange_of_mem budget50002_96 (by omega) (by omega)
  by_cases h112 : i < 128
  · exact onRange_of_mem budget50002_112 (by omega) (by omega)
  by_cases h128 : i < 144
  · exact onRange_of_mem budget50002_128 (by omega) (by omega)
  by_cases h144 : i < 160
  · exact onRange_of_mem budget50002_144 (by omega) (by omega)
  by_cases h160 : i < 176
  · exact onRange_of_mem budget50002_160 (by omega) (by omega)
  by_cases h176 : i < 192
  · exact onRange_of_mem budget50002_176 (by omega) (by omega)
  by_cases h192 : i < 208
  · exact onRange_of_mem budget50002_192 (by omega) (by omega)
  by_cases h208 : i < 224
  · exact onRange_of_mem budget50002_208 (by omega) (by omega)
  by_cases h224 : i < 240
  · exact onRange_of_mem budget50002_224 (by omega) (by omega)
  exact onRange_of_mem budget50002_240 (by omega) (by omega)

private theorem range50002 (hr : EndpointRowIdentity) {n : ℕ}
    (hn : 50002 ≤ n) (hN : n ≤ 50502) (he : Even n) : filteredWeight n ≤ (1/5:ℝ)*n := by
  apply checked_window (L:=50002) (U:=50502) (by decide) (by decide) hn hN he
    (by decide +kernel) (by decide +kernel) hr capsOK50002
  obtain ⟨v,hv⟩ := he
  let i := (n-50002)/2
  have hin : i < 251 := by dsimp [i]; omega
  have hnval : 50002+2*i = n := by dsimp [i]; omega
  rw [← hnval]
  exact of_decide_eq_true (budgets50002 hin)

private theorem row50502_3 : onRange (rowCheck 50502 51000 3) 0 3 :=
  by decide +kernel
private theorem row50502_5 : onRange (rowCheck 50502 51000 5) 0 5 :=
  by decide +kernel
private theorem row50502_7 : onRange (rowCheck 50502 51000 7) 0 7 :=
  by decide +kernel
private theorem row50502_11 : onRange (rowCheck 50502 51000 11) 0 11 :=
  by decide +kernel
private theorem row50502_13 : onRange (rowCheck 50502 51000 13) 0 13 :=
  by decide +kernel
private theorem row50502_15 : onRange (rowCheck 50502 51000 15) 0 15 :=
  by decide +kernel
private theorem row50502_17 : onRange (rowCheck 50502 51000 17) 0 17 :=
  by decide +kernel
private theorem row50502_19 : onRange (rowCheck 50502 51000 19) 0 19 :=
  by decide +kernel
private theorem row50502_21 : onRange (rowCheck 50502 51000 21) 0 21 :=
  by decide +kernel
private theorem row50502_23 : onRange (rowCheck 50502 51000 23) 0 23 :=
  by decide +kernel
private theorem row50502_29 : onRange (rowCheck 50502 51000 29) 0 29 :=
  by decide +kernel
private theorem row50502_31 : onRange (rowCheck 50502 51000 31) 0 31 :=
  by decide +kernel
private theorem row50502_33 : onRange (rowCheck 50502 51000 33) 0 33 :=
  by decide +kernel
private theorem row50502_35 : onRange (rowCheck 50502 51000 35) 0 35 :=
  by decide +kernel
private theorem row50502_37 : onRange (rowCheck 50502 51000 37) 0 37 :=
  by decide +kernel
private theorem row50502_39 : onRange (rowCheck 50502 51000 39) 0 39 :=
  by decide +kernel
private theorem row50502_41 : onRange (rowCheck 50502 51000 41) 0 41 :=
  by decide +kernel
private theorem row50502_43 : onRange (rowCheck 50502 51000 43) 0 43 :=
  by decide +kernel
private theorem row50502_47 : onRange (rowCheck 50502 51000 47) 0 47 :=
  by decide +kernel
private theorem row50502_51 : onRange (rowCheck 50502 51000 51) 0 51 :=
  by decide +kernel
private theorem row50502_53 : onRange (rowCheck 50502 51000 53) 0 53 :=
  by decide +kernel
private theorem row50502_55 : onRange (rowCheck 50502 51000 55) 0 55 :=
  by decide +kernel
private theorem row50502_57 : onRange (rowCheck 50502 51000 57) 0 57 :=
  by decide +kernel
private theorem row50502_59 : onRange (rowCheck 50502 51000 59) 0 59 :=
  by decide +kernel

private theorem capsOK50502 : ∀ d ∈ windowModuli, ∀ a < d, rowCheck 50502 51000 d a := by
  intro d hd a ha
  simp only [windowModuli,mem_insert,mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact onRange_of_mem row50502_3 (Nat.zero_le _) ha
  · exact onRange_of_mem row50502_5 (Nat.zero_le _) ha
  · exact onRange_of_mem row50502_7 (Nat.zero_le _) ha
  · exact onRange_of_mem row50502_11 (Nat.zero_le _) ha
  · exact onRange_of_mem row50502_13 (Nat.zero_le _) ha
  · exact onRange_of_mem row50502_15 (Nat.zero_le _) ha
  · exact onRange_of_mem row50502_17 (Nat.zero_le _) ha
  · exact onRange_of_mem row50502_19 (Nat.zero_le _) ha
  · exact onRange_of_mem row50502_21 (Nat.zero_le _) ha
  · exact onRange_of_mem row50502_23 (Nat.zero_le _) ha
  · exact onRange_of_mem row50502_29 (Nat.zero_le _) ha
  · exact onRange_of_mem row50502_31 (Nat.zero_le _) ha
  · exact onRange_of_mem row50502_33 (Nat.zero_le _) ha
  · exact onRange_of_mem row50502_35 (Nat.zero_le _) ha
  · exact onRange_of_mem row50502_37 (Nat.zero_le _) ha
  · exact onRange_of_mem row50502_39 (Nat.zero_le _) ha
  · exact onRange_of_mem row50502_41 (Nat.zero_le _) ha
  · exact onRange_of_mem row50502_43 (Nat.zero_le _) ha
  · exact onRange_of_mem row50502_47 (Nat.zero_le _) ha
  · exact onRange_of_mem row50502_51 (Nat.zero_le _) ha
  · exact onRange_of_mem row50502_53 (Nat.zero_le _) ha
  · exact onRange_of_mem row50502_55 (Nat.zero_le _) ha
  · exact onRange_of_mem row50502_57 (Nat.zero_le _) ha
  · exact onRange_of_mem row50502_59 (Nat.zero_le _) ha

private theorem budget50502_0 : onRange (budgetCheck 50502) 0 16 :=
  by decide +kernel
private theorem budget50502_16 : onRange (budgetCheck 50502) 16 16 :=
  by decide +kernel
private theorem budget50502_32 : onRange (budgetCheck 50502) 32 16 :=
  by decide +kernel
private theorem budget50502_48 : onRange (budgetCheck 50502) 48 16 :=
  by decide +kernel
private theorem budget50502_64 : onRange (budgetCheck 50502) 64 16 :=
  by decide +kernel
private theorem budget50502_80 : onRange (budgetCheck 50502) 80 16 :=
  by decide +kernel
private theorem budget50502_96 : onRange (budgetCheck 50502) 96 16 :=
  by decide +kernel
private theorem budget50502_112 : onRange (budgetCheck 50502) 112 16 :=
  by decide +kernel
private theorem budget50502_128 : onRange (budgetCheck 50502) 128 16 :=
  by decide +kernel
private theorem budget50502_144 : onRange (budgetCheck 50502) 144 16 :=
  by decide +kernel
private theorem budget50502_160 : onRange (budgetCheck 50502) 160 16 :=
  by decide +kernel
private theorem budget50502_176 : onRange (budgetCheck 50502) 176 16 :=
  by decide +kernel
private theorem budget50502_192 : onRange (budgetCheck 50502) 192 16 :=
  by decide +kernel
private theorem budget50502_208 : onRange (budgetCheck 50502) 208 16 :=
  by decide +kernel
private theorem budget50502_224 : onRange (budgetCheck 50502) 224 16 :=
  by decide +kernel
private theorem budget50502_240 : onRange (budgetCheck 50502) 240 10 :=
  by decide +kernel

private theorem budgets50502 {i : ℕ} (hi : i < 250) : budgetCheck 50502 i := by
  by_cases h0 : i < 16
  · exact onRange_of_mem budget50502_0 (by omega) (by omega)
  by_cases h16 : i < 32
  · exact onRange_of_mem budget50502_16 (by omega) (by omega)
  by_cases h32 : i < 48
  · exact onRange_of_mem budget50502_32 (by omega) (by omega)
  by_cases h48 : i < 64
  · exact onRange_of_mem budget50502_48 (by omega) (by omega)
  by_cases h64 : i < 80
  · exact onRange_of_mem budget50502_64 (by omega) (by omega)
  by_cases h80 : i < 96
  · exact onRange_of_mem budget50502_80 (by omega) (by omega)
  by_cases h96 : i < 112
  · exact onRange_of_mem budget50502_96 (by omega) (by omega)
  by_cases h112 : i < 128
  · exact onRange_of_mem budget50502_112 (by omega) (by omega)
  by_cases h128 : i < 144
  · exact onRange_of_mem budget50502_128 (by omega) (by omega)
  by_cases h144 : i < 160
  · exact onRange_of_mem budget50502_144 (by omega) (by omega)
  by_cases h160 : i < 176
  · exact onRange_of_mem budget50502_160 (by omega) (by omega)
  by_cases h176 : i < 192
  · exact onRange_of_mem budget50502_176 (by omega) (by omega)
  by_cases h192 : i < 208
  · exact onRange_of_mem budget50502_192 (by omega) (by omega)
  by_cases h208 : i < 224
  · exact onRange_of_mem budget50502_208 (by omega) (by omega)
  by_cases h224 : i < 240
  · exact onRange_of_mem budget50502_224 (by omega) (by omega)
  exact onRange_of_mem budget50502_240 (by omega) (by omega)

private theorem range50502 (hr : EndpointRowIdentity) {n : ℕ}
    (hn : 50502 ≤ n) (hN : n ≤ 51000) (he : Even n) : filteredWeight n ≤ (1/5:ℝ)*n := by
  apply checked_window (L:=50502) (U:=51000) (by decide) (by decide) hn hN he
    (by decide +kernel) (by decide +kernel) hr capsOK50502
  obtain ⟨v,hv⟩ := he
  let i := (n-50502)/2
  have hin : i < 250 := by dsimp [i]; omega
  have hnval : 50502+2*i = n := by dsimp [i]; omega
  rw [← hnval]
  exact of_decide_eq_true (budgets50502 hin)

/-- Universal finite estimate from the checked arithmetic and the 72 histogram identities. -/
theorem window_range_51000 (hr : EndpointRowIdentity) {n : ℕ}
    (hn : 50000 < n) (hN : n ≤ 51000) (he : Even n) : filteredWeight n ≤ (1/5:ℝ)*n := by
  by_cases h : n ≤ 50502
  · apply range50002 hr _ h he
    obtain ⟨v,hv⟩ := he
    omega
  · exact range50502 hr (by omega) hN he

end GoldbachFinite

#print axioms GoldbachFinite.window_range_51000
