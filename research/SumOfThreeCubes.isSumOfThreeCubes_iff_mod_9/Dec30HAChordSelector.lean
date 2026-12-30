import Dec30HAChordZone

/-! A critical choice on every modulus. Full compatibility holds in either region and away from the exceptional denominator. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Splice
variable {X Y Z : Vec} {U : ℕ → Vec}


def chooseRow (E : ℤ) (T U : ℕ → Vec) (q : ℕ) :=
  if FirstRegion E q then T q else U q

structure Selected (n E C : ℤ) (V : ℕ → Vec) : Prop where
  pos : 0 < C
  precise : ∀ q : ℕ, 0 < q → (q:ℤ)^2 ∣ cube (V q)-n
  size : ∀ q : ℕ, 0 < q → sz (V q)^3 ≤ C^3*(q:ℤ)^4
  common : ∀ q r g B : ℕ, Cut E q g B → q ∣ r → 0 < r → Same g (V q) (V r)
  agree : ∀ q r : ℕ, 0 < q → 0 < r → q ∣ r → (FirstRegion E q ↔ FirstRegion E r) →
    Same q (V q) (V r)

theorem ChordPair.select (h : ChordPair n E C T U) : Selected n E C (chooseRow E T U) := by
  refine ⟨h.pos,?_,?_,?_,?_⟩
  · intro q p
    unfold chooseRow
    split
    · exact h.first.precise _ p
    exact h.second.precise _ p
  · intro q p
    unfold chooseRow
    split
    · exact (h.sizes p).1 ‹_›
    exact (h.sizes p).2 ‹_›
  · intro q r g B k dv v i
    have p : 0 < q := k.eq ▸ Nat.mul_pos k.gp k.bp
    have d : (g:ℤ) ∣ q := ⟨B,k.int_eq.symm⟩
    have a := (Int.modEq_iff_dvd.mpr (h.first.compatible q r p v dv i)).of_dvd d
    have b := (Int.modEq_iff_dvd.mpr (h.second.compatible q r p v dv i)).of_dvd d
    have c := (h.data q g B k).1 i
    unfold chooseRow
    split <;> split
    · exact a
    · exact c.trans b
    · exact c.symm.trans a
    exact b
  intro q r p v dv e i
  unfold chooseRow
  rw [e]
  split
  · exact Int.modEq_iff_dvd.mpr (h.first.compatible q r p v dv i)
  exact Int.modEq_iff_dvd.mpr (h.second.compatible q r p v dv i)

theorem Selected.powers {V : ℕ → Vec} (h : Selected n E C V)
    (p : 0 < q) (a : 0 < i) (l : i ≤ j) : Same ((q^i:ℕ):ℤ) (V (q^i)) (V (q^j)) :=
  h.agree _ _ (Nat.pow_pos p) (Nat.pow_pos p) (pow_dvd_pow q l)
    ((region_pow p a).trans (region_pow p (a.trans_le l)).symm)

theorem Selected.away {V : ℕ → Vec} (h : Selected n E C V)
    (p : 0 < q) (s : 0 < r) (dv : q ∣ r) (c : IsCoprime E (q:ℤ)) :
    Same q (V q) (V r) :=
  h.common q r q 1 ⟨mul_one _,p,by decide,c,0,by simp⟩ dv s

theorem selected_iff (n : ℤ) (L : ℕ) :
    (∃ (d : ℕ) (C : ℤ) (T U : ℕ → Vec), LargeFactors L d ∧ Squarefree d ∧
      Row n T ∧ Row n U ∧ Selected n d C (chooseRow d T U)) ↔
      ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  refine ⟨fun ⟨_,_,_,_,_,_,v,_⟩ => valid v,?_⟩
  intro ok
  obtain ⟨d,l,s,C,T,U,h⟩ := twins ok L
  exact ⟨d,C,T,U,l,s,h.first,h.second,h.select⟩

theorem selected_prime (pv : PrimeDenominatorForms.BinaryCubicPrimeValues)
    (ok : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (L : ℕ) :
    ∃ (p : ℕ) (C : ℤ) (T U : ℕ → Vec), L < p ∧ p.Prime ∧
      Row n T ∧ Row n U ∧ Selected n p C (chooseRow p T U) := by
  obtain ⟨p,l,s,C,T,U,h⟩ := twins_prime pv ok L
  exact ⟨p,C,T,U,l,s,h.first,h.second,h.select⟩

#print axioms selected_iff
#print axioms selected_prime
#print axioms Selected.powers
#print axioms Selected.away

end
end ThreeCubesResearch.HA
