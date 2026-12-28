import Dec28EBOrder

namespace ThreeCubesResearch.QuadraticContact

local notation "v" => padicValRat 3
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem integral (x : ℤ) : H (x:ℚ) 0 :=
  Or.inr (by rw [padicValRat.of_int];omega)

theorem integer {x : ℤ} (h : ¬3∣x) : E (x:ℚ) 0 := by
  refine ⟨by exact_mod_cast (show x ≠ 0 from fun e => h (e ▸ dvd_zero _)),?_⟩
  rw [padicValRat.of_int,padicValInt.eq_zero_of_not_dvd h];rfl

theorem level {n : ℤ} (h : 3∣n) (j : ¬9∣n) : E (n:ℚ) 1 := by
  obtain ⟨r,rfl⟩ := h
  have u : ¬3∣r := by omega
  push_cast
  exact (show E 3 1 from ⟨by norm_num,QuarticTrace.val3⟩).mul (integer u)

theorem e3 : E 3 1 := ⟨by norm_num,QuarticTrace.val3⟩

theorem e1 : E 1 0 := by
  simpa using (integer (x:=1) (by decide))

theorem e2 : E 2 0 := by
  simpa using (integer (x:=2) (by decide))

theorem e4 : E 4 0 := by
  simpa using (integer (x:=4) (by decide))

theorem e5 : E 5 0 := by
  simpa using (integer (x:=5) (by decide))

theorem e6 : E 6 1 := by
  have z := (e3.pow 1).mul (integer (x:=2) (by decide))
  norm_num at z
  exact z

theorem e7 : E 7 0 := by
  simpa using (integer (x:=7) (by decide))

theorem e8 : E 8 0 := by
  simpa using (integer (x:=8) (by decide))

theorem e9 : E 9 2 := by
  have z := (e3.pow 2).mul (integer (x:=1) (by decide))
  norm_num at z
  exact z

theorem e12 : E 12 1 := by
  have z := (e3.pow 1).mul (integer (x:=4) (by decide))
  norm_num at z
  exact z

theorem e15 : E 15 1 := by
  have z := (e3.pow 1).mul (integer (x:=5) (by decide))
  norm_num at z
  exact z

theorem e16 : E 16 0 := by
  simpa using (integer (x:=16) (by decide))

theorem e18 : E 18 2 := by
  have z := (e3.pow 2).mul (integer (x:=2) (by decide))
  norm_num at z
  exact z

theorem e21 : E 21 1 := by
  have z := (e3.pow 1).mul (integer (x:=7) (by decide))
  norm_num at z
  exact z

theorem e24 : E 24 1 := by
  have z := (e3.pow 1).mul (integer (x:=8) (by decide))
  norm_num at z
  exact z

theorem e27 : E 27 3 := by
  have z := (e3.pow 3).mul (integer (x:=1) (by decide))
  norm_num at z
  exact z

theorem e32 : E 32 0 := by
  simpa using (integer (x:=32) (by decide))

theorem e45 : E 45 2 := by
  have z := (e3.pow 2).mul (integer (x:=5) (by decide))
  norm_num at z
  exact z

theorem e54 : E 54 3 := by
  have z := (e3.pow 3).mul (integer (x:=2) (by decide))
  norm_num at z
  exact z

theorem e63 : E 63 2 := by
  have z := (e3.pow 2).mul (integer (x:=7) (by decide))
  norm_num at z
  exact z

theorem e81 : E 81 4 := by
  have z := (e3.pow 4).mul (integer (x:=1) (by decide))
  norm_num at z
  exact z

theorem e108 : E 108 3 := by
  have z := (e3.pow 3).mul (integer (x:=4) (by decide))
  norm_num at z
  exact z

theorem e135 : E 135 3 := by
  have z := (e3.pow 3).mul (integer (x:=5) (by decide))
  norm_num at z
  exact z

theorem e154 : E 154 0 := by
  simpa using (integer (x:=154) (by decide))

theorem e216 : E 216 3 := by
  have z := (e3.pow 3).mul (integer (x:=8) (by decide))
  norm_num at z
  exact z

theorem e324 : E 324 4 := by
  have z := (e3.pow 4).mul (integer (x:=4) (by decide))
  norm_num at z
  exact z

theorem e378 : E 378 3 := by
  have z := (e3.pow 3).mul (integer (x:=14) (by decide))
  norm_num at z
  exact z

theorem e405 : E 405 4 := by
  have z := (e3.pow 4).mul (integer (x:=5) (by decide))
  norm_num at z
  exact z

theorem e423 : E 423 2 := by
  have z := (e3.pow 2).mul (integer (x:=47) (by decide))
  norm_num at z
  exact z

#print axioms level

end ThreeCubesResearch.QuadraticContact
