import Dec28XSRawStair

/-! Upper bounds for the ordinary binary prefix tests. -/
namespace ThreeCubesResearch.XS.Binary

theorem raw_schedule {n : ℤ} (hn : n%2=1) {r : ℕ → ℕ} {a b L : ℕ}
    (hb : 0<b) (hba : b≤a)
    (small : ∀ j≤3*a+b+2, r j≤2*b) (large : ∀ j≤L, r j≤2*(a+b)) :
    ∃ x y z : ℤ, Precise n (raw x) (raw y) (raw z) L 0 ∧
      ∀ j≤L, 3*b+2≤j → Precise n (raw x) (raw y) (raw z) j (r j) := by
  obtain ⟨x,y,z,e0,h⟩ := raw_stair hn (hb.trans_le hba) hb hba L
  refine ⟨x,y,z,e0,?_⟩
  intro j hj h'
  by_cases e : 3*a+b+2≤j
  · exact (pow_dvd_pow (2:ℤ) (Nat.add_le_add_left (large j hj) j)).trans ((h j hj).2 e)
  · exact (pow_dvd_pow (2:ℤ) (Nat.add_le_add_left (small j (by omega)) j)).trans ((h j hj).1 h')

theorem raw_log_schedule {n : ℤ} (hn : n%2=1) (L : ℕ) :
    ∃ x y z : ℤ, Precise n (raw x) (raw y) (raw z) L 0 ∧
      ∀ j≤L, 3*Nat.log 2 (Nat.log 2 L)+11≤j → Precise n (raw x) (raw y) (raw z) j (Nat.log 2 j) := by
  let t := Nat.log 2 L
  let b := Nat.log 2 t+3
  have hb : 0<b := by unfold b; omega
  have e := Nat.log_le_self 2 t
  have hba : b≤t+4 := by unfold b; omega
  rw [show 3*Nat.log 2 (Nat.log 2 L)+11=3*b+2 by unfold b t; omega]
  apply raw_schedule hn hb hba
  · intro j hj
    have h := Nat.lt_pow_succ_log_self (b:=2) (by decide) t
    have u : j≤2^(Nat.log 2 t+1+5) := by
      rw [pow_add _ _ 5]
      omega
    have v := Nat.log_mono_right (b:=2) u
    rw [Nat.log_pow (by decide)] at v
    unfold b
    omega
  · intro j hj
    have h : Nat.log 2 j≤t := Nat.log_mono_right hj
    omega

theorem raw_sqrt_schedule {n : ℤ} (hn : n%2=1) (L : ℕ) :
    ∃ x y z : ℤ, Precise n (raw x) (raw y) (raw z) L 0 ∧
      ∀ j≤L, 3*Nat.sqrt (Nat.sqrt L)+11≤j → Precise n (raw x) (raw y) (raw z) j (Nat.sqrt j) := by
  let t := Nat.sqrt L
  let b := Nat.sqrt t+3
  have hb : 0<b := by unfold b; omega
  have e := Nat.sqrt_le_self t
  have hba : b≤t+4 := by unfold b; omega
  rw [show 3*Nat.sqrt (Nat.sqrt L)+11=3*b+2 by unfold b t; omega]
  apply raw_schedule hn hb hba
  · intro j hj
    apply Nat.le_of_lt_succ
    rw [Nat.sqrt_lt]
    unfold b at *
    nlinarith [Nat.sqrt_le_add t]
  · intro j hj
    have h : Nat.sqrt j≤t := Nat.sqrt_le_sqrt hj
    omega


#print axioms raw_log_schedule
#print axioms raw_sqrt_schedule
end ThreeCubesResearch.XS.Binary
