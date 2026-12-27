import Dec27TurnInert

/-! An infinite set of globally obstructed order elements with reciprocal
points on each twist and integral matching points at every completion. -/
namespace ThreeCubesResearch.ReciprocalPlane.Turn
open Compression

variable {n z r s t p q f w : ℤ}

theorem pinned187 (hc : Concentrated s t) (h : IsCoprime p q)
    (ht : test 187 r s t p q f w) : p=187 ∨ p= -187 := by
  have ha : 11∣p := concentrated_inert (l:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) hc h ht
  have hb : 17∣p := concentrated_inert (l:=17) (by decide) (by decide) (by decide)
    (by decide) (by decide) hc h ht
  have hd : 187∣p := by omega
  exact Int.natAbs_eq_natAbs_iff.mp (Nat.dvd_antisymm
    (Int.natAbs_dvd_natAbs.mpr (ht.divisors h).1) (Int.natAbs_dvd_natAbs.mpr hd))

theorem no187 (hn : norm 187 r s t=n) (hs : n∣s-1) (ht : n∣t)
    (h0 : t≠0) (hc : Concentrated s t) (p q f w : ℤ) : ¬test 187 r s t p q f w := by
  intro h
  obtain ⟨i,j,a,b,hij,h'⟩ := h.reduce
  have hf : 2∣187*H t s 187 := by
    have e : ((187*H t s 187:ℤ):ZMod 9)^2=4 := by
      obtain ⟨s9,t9⟩ := hc 9 (by decide) (by decide)
      unfold H
      push_cast
      rw [s9,t9]
      decide
    rcases pinned187 hc hij h' with rfl|hi
    · exact (force (by decide) hij hn hs ht h0 e (point_iff.mpr h')).even
    · subst i
      have hneg := neg_point (point_iff.mpr h')
      rw [neg_neg] at hneg
      exact (force (by decide) (by
        obtain ⟨x,y,e⟩ := hij
        exact ⟨-x,-y,by linear_combination e⟩) hn hs ht h0 e hneg).even
  have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hf
  obtain ⟨s2,t2⟩ := hc 2 (by decide) (by decide)
  unfold H at hm
  push_cast at hm
  rw [s2,t2] at hm
  exact (by decide : ¬((187:ZMod 2)*(187*0^3-1^3)=0)) hm

theorem noncube187 : Noncube 187 := by
  intro k hk
  have he := congrArg (fun z : ℤ => (z:ZMod 9)) hk
  push_cast at he
  exact (by decide : ∀ a : ZMod 9, (187:ZMod 9)≠a^3) _ he

theorem failure187 (z m : ℤ) (hm : m≠0) :
    let n := z^3+187
    ∃ r s t : ℤ, norm 187 r s t=n ∧ t≠0 ∧ s≠0 ∧ H t s 187≠0 ∧
      Primitive n 187 m s t ∧ Everywhere 187 r s t 187 ∧
      ∀ p q f w : ℤ, ¬test 187 r s t p q f w := by
  intro n
  obtain ⟨r,s,t,hn,ht,hs,hh,_,es,et,hc,hprim,he⟩ :=
    fixed_shift_concentrated noncube187 (z:=z) (n:=n) rfl hm
      (by unfold Allow9 Sign9;decide) (by unfold AwaySeven;decide)
  have dn := dvd_mul_right n m
  exact ⟨r,s,t,hn,ht,hs,hh,hprim,he,no187 hn (dn.trans es) (dn.trans et) ht hc⟩

#print axioms no187
#print axioms failure187
end ThreeCubesResearch.ReciprocalPlane.Turn
