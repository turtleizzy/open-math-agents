import Mathlib

/-! Congruence conditions for three input primes and the fourth linear form. -/
namespace A399669.Energy

abbrev Triple (R : Type*) := R × R × R

def form {R : Type*} [Ring R] (t : Triple R) : R :=
  t.1*t.2.1*t.2.2*(t.1+t.2.1-t.2.2)

/-- Number of residue triples for which the product of the four forms vanishes. -/
noncomputable def zeroCount (d : ℕ) : ℕ := Nat.card {t : Triple (ZMod d) // form t=0}

/-- Number of residue triples in which all four factors are units. -/
noncomputable def cellCount (d : ℕ) : ℕ := Nat.card {t : Triple (ZMod d) // IsUnit (form t)}

theorem zeroCount_eq_card_filter (d : ℕ) [NeZero d] :
    zeroCount d = (Finset.univ.filter fun t : Triple (ZMod d) => form t=0).card := by
  classical
  rw [zeroCount,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem cellCount_eq_card_filter (d : ℕ) [NeZero d] :
    cellCount d = (Finset.univ.filter fun t : Triple (ZMod d) => IsUnit (form t)).card := by
  classical
  rw [cellCount,Nat.card_eq_fintype_card,Fintype.card_subtype]

private def crtTriple {m n : ℕ} (h : m.Coprime n) :
    Triple (ZMod (m*n)) ≃ Triple (ZMod m) × Triple (ZMod n) :=
  let e := ZMod.chineseRemainder h
  { toFun t := (((e t.1).1,(e t.2.1).1,(e t.2.2).1),((e t.1).2,(e t.2.1).2,(e t.2.2).2))
    invFun u := (e.symm (u.1.1,u.2.1), e.symm (u.1.2.1,u.2.2.1), e.symm (u.1.2.2,u.2.2.2))
    left_inv t := by rcases t with ⟨x,y,z⟩; simp
    right_inv t := by rcases t with ⟨⟨a,b,c⟩,d,f,g⟩; simp }

private theorem crt_form {m n : ℕ} (h : m.Coprime n) (t : Triple (ZMod (m*n))) :
    ZMod.chineseRemainder h (form t) = (form ((crtTriple h t).1),form ((crtTriple h t).2)) := by
  ext <;> simp [form,crtTriple]

theorem zeroCount_mul {m n : ℕ} (h : m.Coprime n) :
    zeroCount (m*n) = zeroCount m * zeroCount n := by
  let e := crtTriple h
  let P (t : Triple (ZMod m)) := form t=0
  let Q (t : Triple (ZMod n)) := form t=0
  have he (t : Triple (ZMod (m*n))) : form t=0 ↔ P (e t).1 ∧ Q (e t).2 := by
    change form t=0 ↔ form ((crtTriple h t).1)=0 ∧ form ((crtTriple h t).2)=0
    rw [← (ZMod.chineseRemainder h).injective.eq_iff,map_zero,crt_form]
    exact Prod.ext_iff
  let F := (Equiv.subtypeEquiv e he).trans (Equiv.subtypeProdEquivProd (p:=P) (q:=Q))
  exact (Nat.card_congr F).trans (Nat.card_prod _ _)

theorem cellCount_mul {m n : ℕ} (h : m.Coprime n) :
    cellCount (m*n) = cellCount m * cellCount n := by
  let e := crtTriple h
  let P (t : Triple (ZMod m)) := IsUnit (form t)
  let Q (t : Triple (ZMod n)) := IsUnit (form t)
  have he (t : Triple (ZMod (m*n))) : IsUnit (form t) ↔ P (e t).1 ∧ Q (e t).2 := by
    rw [← (MulEquiv.isUnit_map (ZMod.chineseRemainder h)),crt_form,Prod.isUnit_iff]
  let F := (Equiv.subtypeEquiv e he).trans (Equiv.subtypeProdEquivProd (p:=P) (q:=Q))
  exact (Nat.card_congr F).trans (Nat.card_prod _ _)

end A399669.Energy
#print axioms A399669.Energy.zeroCount_mul
#print axioms A399669.Energy.cellCount_mul
