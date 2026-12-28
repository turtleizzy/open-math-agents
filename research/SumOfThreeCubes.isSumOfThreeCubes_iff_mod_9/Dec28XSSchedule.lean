import Dec28XSStair

/-! Quantitative tests using the two successive lifts. -/
namespace ThreeCubesResearch.XS.Sparse

open Finset Branch

theorem test_of_prefix {n : ℤ} {r : ℕ → ℕ} {L M : ℕ} {a b c : ℤ}
    (t : ∀ j≤2*L, M≤j → Precise n (sample a) (sample b) (sample c) j (r j)) :
    test n r M L := by
  refine ⟨(sample a).val (2*L),(sample b).val (2*L),(sample c).val (2*L),
    (sample a).bound _,(sample b).bound _,(sample c).bound _,?_⟩
  intro N hn
  have same (u : ℤ) (j : ℕ) (hj : j∈Icc N (2*N)) :
      (sample ((sample u).val (2*L))).val j=(sample u).val j := by
    apply sample_congr (L:=2*L)
    · exact (center_spec _ (pow_pos (by decide : (0:ℤ)<2) _)).2
    · have h := mem_Icc.mp hj
      omega
  rw [identical (u:=sample a) (v:=sample b) (w:=sample c)
    (fun j hj => ⟨same a j hj,same b j hj,same c j hj⟩)]
  rw [←card_range M]
  apply card_le_card
  intro j hj
  obtain ⟨h,ne⟩ := mem_filter.mp hj
  have := mem_Icc.mp h
  rw [mem_range]
  exact lt_of_not_ge (fun h' => ne (t _ (by omega) h'))

theorem schedule {n : ℤ} (hn : n%2=1) {r : ℕ → ℕ} {a b L : ℕ}
    (hb : 0<b) (hba : b≤a)
    (small : ∀ j≤3*a+b+2, r j≤2*b) (large : ∀ j≤2*L, r j≤2*(a+b)) :
    test n r (3*b+2) L := by
  obtain ⟨x,y,z,h⟩ := stair hn (hb.trans_le hba) hb hba (2*L)
  apply test_of_prefix (a:=x) (b:=y) (c:=z)
  intro j hj h'
  by_cases e : 3*a+b+2≤j
  · exact (pow_dvd_pow (2:ℤ) (Nat.add_le_add_left (large j hj) j)).trans ((h j hj).2 e)
  · exact (pow_dvd_pow (2:ℤ) (Nat.add_le_add_left (small j (by omega)) j)).trans ((h j hj).1 h')

theorem log_schedule {n : ℤ} (hn : n%2=1) (L : ℕ) :
    test n (Nat.log 2) (3*Nat.log 2 (Nat.log 2 (2*L))+11) L := by
  let t := Nat.log 2 (2*L)
  let b := Nat.log 2 t+3
  have hb : 0<b := by unfold b; omega
  have e := Nat.log_le_self 2 t
  have hba : b≤t+4 := by unfold b; omega
  rw [show 3*Nat.log 2 (Nat.log 2 (2*L))+11=3*b+2 by unfold b t; omega]
  apply schedule hn hb hba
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

theorem sqrt_schedule {n : ℤ} (hn : n%2=1) (L : ℕ) :
    test n Nat.sqrt (3*Nat.sqrt (Nat.sqrt (2*L))+11) L := by
  let t := Nat.sqrt (2*L)
  let b := Nat.sqrt t+3
  have hb : 0<b := by unfold b; omega
  have e := Nat.sqrt_le_self t
  have hba : b≤t+4 := by unfold b; omega
  rw [show 3*Nat.sqrt (Nat.sqrt (2*L))+11=3*b+2 by unfold b t; omega]
  apply schedule hn hb hba
  · intro j hj
    apply Nat.le_of_lt_succ
    rw [Nat.sqrt_lt]
    unfold b at *
    nlinarith [Nat.sqrt_le_add t]
  · intro j hj
    have h : Nat.sqrt j≤t := Nat.sqrt_le_sqrt hj
    omega

#print axioms log_schedule
#print axioms sqrt_schedule
end ThreeCubesResearch.XS.Sparse
