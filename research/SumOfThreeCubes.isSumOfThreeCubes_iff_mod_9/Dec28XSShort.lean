import Dec28XSRecovery

/-! Canonical statement using short signed representatives at every depth. -/
namespace ThreeCubesResearch.XS

structure Short where
  val : ℕ → ℤ
  bound : ∀ j, |val j| < 2^j
  stable : ∀ j, (2:ℤ)^j ∣ val (j+1)-val j

def Precise (n : ℤ) (x y z : Short) (j r : ℕ) : Prop :=
  (2:ℤ)^(j+r) ∣ x.val j^3 + y.val j^3 + z.val j^3 - n

theorem Short.exists_digit (d : Short) (j : ℕ) :
    ∃ a : ℤ, |a| ≤ 2 ∧ d.val (j+1) = d.val j + 2^j*a := by
  obtain ⟨a,ha⟩ := d.stable j
  have up := (abs_sub _ _).trans_lt (add_lt_add (d.bound (j+1)) (d.bound j))
  rw [ha,abs_mul,abs_of_pos (pow_pos (by decide : (0:ℤ) < 2) j),pow_succ] at up
  have small : |a| < 3 := by
    apply lt_of_mul_lt_mul_left _ (pow_nonneg (by decide : (0:ℤ) ≤ 2) j)
    linarith
  exact ⟨a,by omega,by omega⟩

noncomputable def Short.toDigits (d : Short) : Digits where
  val := d.val
  step j := (d.exists_digit j).choose
  short j := (d.exists_digit j).choose_spec.1
  next j := (d.exists_digit j).choose_spec.2

theorem recover_short {n : ℤ} (x y z : Short)
    (h : ∀ r, ∃ M, ∀ j ≥ M, Precise n x y z j r) : Represented n :=
  recover x.toDigits y.toDigits z.toDigits h

def cut (a : ℤ) (j : ℕ) : ℤ := if |a| < 2^j then a else a % 2^j

theorem cut_eq (a : ℤ) (j : ℕ) : cut a j ≡ a [ZMOD (2:ℤ)^j] := by
  unfold cut
  split
  · exact Int.ModEq.refl _
  · exact Int.mod_modEq _ _

def truncate (a : ℤ) : Short where
  val := cut a
  bound j := by
    unfold cut
    split
    · assumption
    · have hp : (0:ℤ)<2^j := pow_pos (by decide) _
      rw [abs_of_nonneg (Int.emod_nonneg _ hp.ne')]
      exact Int.emod_lt_of_pos _ hp
  stable j := ((cut_eq a j).trans ((cut_eq a (j+1)).symm.of_dvd
    (pow_dvd_pow _ (Nat.le_succ j)))).dvd

theorem truncate_eq (a : ℤ) : ∃ M : ℕ, ∀ j ≥ M, (truncate a).val j = a := by
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt |a| (by decide : (1:ℤ)<2)
  refine ⟨M, fun j hj => ?_⟩
  have h : |a| < 2^j := hM.trans_le (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) hj)
  exact if_pos h

theorem exact_iff_short (n : ℤ) :
    (∃ a b c : ℤ, n=a^3+b^3+c^3) ↔
    ∃ x y z : Short, ∀ r, ∃ M, ∀ j ≥ M, Precise n x y z j r := by
  constructor
  · rintro ⟨a,b,c,rfl⟩
    obtain ⟨A,hA⟩ := truncate_eq a
    obtain ⟨B,hB⟩ := truncate_eq b
    obtain ⟨C,hC⟩ := truncate_eq c
    refine ⟨truncate a,truncate b,truncate c,fun r => ⟨max (max A B) C,?_⟩⟩
    intro j hj
    unfold Precise
    rw [hA j (by omega), hB j (by omega), hC j (by omega),sub_self]
    exact dvd_zero _
  · rintro ⟨x,y,z,h⟩
    obtain ⟨a,b,c,he⟩ := recover_short x y z h
    exact ⟨a,b,c,he.symm⟩

#print axioms recover_short
#print axioms exact_iff_short
end ThreeCubesResearch.XS
