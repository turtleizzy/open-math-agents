import EnergyCells

/-! Exact local densities for the four linear forms in a prime modulus. -/
namespace A399669.Energy

private theorem good_iff {p : ℕ} [Fact p.Prime] (t : Triple (ZMod p)) :
    IsUnit (form t) ↔ t.1≠0 ∧ t.2.1≠0 ∧ t.2.2≠0 ∧ t.1+t.2.1≠t.2.2 := by
  simp [form,isUnit_iff_ne_zero,sub_ne_zero,and_assoc]

private abbrev Nonzero (p : ℕ) := {z : ZMod p // z≠0}

private def unitTriples (p : ℕ) [Fact p.Prime] :
    {t : Triple (ZMod p) // IsUnit (form t)} ≃
      {t : Triple (Nonzero p) // (t.1:ZMod p)+(t.2.1:ZMod p)≠(t.2.2:ZMod p)} where
  toFun t :=
    let h := (good_iff t.val).1 t.property
    ⟨(⟨t.val.1,h.1⟩,⟨t.val.2.1,h.2.1⟩,⟨t.val.2.2,h.2.2.1⟩),h.2.2.2⟩
  invFun t := ⟨(t.val.1,t.val.2.1,t.val.2.2), (good_iff _).2
    ⟨t.val.1.property,t.val.2.1.property,t.val.2.2.property,t.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def badTriples (p : ℕ) [Fact p.Prime] :
    {t : Triple (Nonzero p) // (t.1:ZMod p)+(t.2.1:ZMod p)=(t.2.2:ZMod p)} ≃
      Σ z : Nonzero p, {x : Nonzero p // x≠z} where
  toFun t := ⟨t.val.2.2,t.val.1,fun h => t.val.2.1.property (by
    have h1 := congrArg Subtype.val h
    have h2 := t.property
    change (t.val.1:ZMod p)=(t.val.2.2:ZMod p) at h1
    rw [h1] at h2
    exact add_left_cancel (show t.val.2.2.val + t.val.2.1.val = t.val.2.2.val + 0 by simpa using h2))⟩
  invFun u :=
    let y : Nonzero p := ⟨u.1.val-u.2.val.val, sub_ne_zero.mpr
      (fun hh => u.2.property (Subtype.ext hh.symm))⟩
    ⟨(u.2.val,y,u.1), by dsimp only [y]; abel⟩
  left_inv t := by
    apply Subtype.ext
    rcases t with ⟨⟨x,y,z⟩,h⟩
    change (x,⟨(z:ZMod p)-x,_⟩,z)=(x,y,z)
    congr 2
    apply Subtype.ext
    change (z:ZMod p)-x=y
    rw [←h]
    abel
  right_inv _ := rfl

private theorem card_excluding_one {α : Type*} [Fintype α] [DecidableEq α] (x : α) :
    Fintype.card {z : α // z ≠ x} = Fintype.card α - 1 := by
  classical
  rw [Fintype.card_subtype_compl]
  have he : Fintype.card {z : α // z=x} = 1 := by simp
  rw [he]

theorem cellCount_prime {p : ℕ} (hp : p.Prime) :
    cellCount p = (p-1)^3 - (p-1)*(p-2) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hU : Fintype.card (Nonzero p) = p-1 := by
    rw [show Fintype.card (Nonzero p) = Fintype.card (ZMod p) - 1 from card_excluding_one (0 : ZMod p),ZMod.card]
  have hbad : Fintype.card {t : Triple (Nonzero p) // (t.1:ZMod p)+(t.2.1:ZMod p)=(t.2.2:ZMod p)}
      = (p-1)*(p-2) := by
    rw [Fintype.card_congr (badTriples p),Fintype.card_sigma]
    simp [hU,Nat.sub_sub]
  rw [cellCount,Nat.card_congr (unitTriples p),Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl,hbad,Fintype.card_prod,Fintype.card_prod,hU]
  rw [pow_succ, pow_two, mul_assoc]

theorem zeroCount_prime {p : ℕ} (hp : p.Prime) :
    zeroCount p = 4*p^2-6*p+3 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hsplit : zeroCount p + cellCount p = p^3 := by
    rw [zeroCount_eq_card_filter,cellCount_eq_card_filter]
    simp only [isUnit_iff_ne_zero]
    rw [Finset.card_filter_add_card_filter_not,Finset.card_univ]
    simp [Triple,ZMod.card,pow_succ,mul_assoc]
  rw [cellCount_prime hp] at hsplit
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hp.two_le
  rw [hk] at hsplit ⊢
  simp only [Nat.add_sub_cancel_left] at hsplit
  have hd : (2+k)-1=k+1 := by omega
  rw [hd] at hsplit
  have hfirst : (k+1)*k ≤ (k+1)^3 := by nlinarith [Nat.zero_le (k^3), Nat.zero_le (k^2)]
  have hsecond : 6*(2+k) ≤ 4*(2+k)^2 := by nlinarith
  have ht := Nat.sub_add_cancel hfirst
  have hu := Nat.sub_add_cancel hsecond
  nlinarith

end A399669.Energy
#print axioms A399669.Energy.cellCount_prime
#print axioms A399669.Energy.zeroCount_prime
