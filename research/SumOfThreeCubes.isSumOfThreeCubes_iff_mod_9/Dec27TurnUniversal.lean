import Dec27TurnAll

/-! Every nonzero admissible target has arbitrarily large shifts with infinitely
many globally primitive slopes passing the simultaneous test at every place. -/
namespace ThreeCubesResearch.ReciprocalPlane.Turn

variable {n : ℤ}

theorem residues (hn : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) :
    (n:ZMod 9)≠4 ∧ (n:ZMod 9)≠5 := by
  constructor
  · intro h
    exact hn (.inl ((ZMod.intCast_eq_intCast_iff n 4 9).mp (by simpa using h)))
  · intro h
    exact hn (.inr ((ZMod.intCast_eq_intCast_iff n 5 9).mp (by simpa using h)))

private theorem shifts9 : ∀ a : ZMod 9, a≠4 → a≠5 → ∃ b : ZMod 9, Allow9 (a-b^3) := by
  unfold Allow9 Sign9
  decide

private theorem shifts7 : ∀ a : ZMod 7, ∃ b : ZMod 7,
    a-b^3≠3 ∧ a-b^3≠ -3 := by decide

theorem choose_shift (h0 : n≠0) (hn : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) (M : ℕ) :
    ∃ z d : ℤ, (M:ℤ)<z ∧ n=z^3+d ∧ Noncube d ∧ Allow9 d ∧ AwaySeven d := by
  obtain ⟨hn4,hn5⟩ := residues hn
  obtain ⟨i,hi⟩ := shifts9 _ hn4 hn5
  obtain ⟨j,hj⟩ := shifts7 n
  let z : ℤ := 28*(i.val:ℤ)+36*(j.val:ℤ)+63*((n.natAbs:ℤ)+M+3)
  have hz9 : (z:ZMod 9)=i := by
    unfold z
    push_cast
    rw [show (28:ZMod 9)=1 by decide,show (36:ZMod 9)=0 by decide,
      show (63:ZMod 9)=0 by decide]
    simp
  have hz7 : (z:ZMod 7)=j := by
    unfold z
    push_cast
    rw [show (28:ZMod 7)=0 by decide,show (36:ZMod 7)=1 by decide,
      show (63:ZMod 7)=0 by decide]
    simp
  exact ⟨z,n-z^3,by unfold z;omega,by ring,noncube_shift h0 (by unfold z;omega),
    by simpa only [Int.cast_sub,Int.cast_pow,hz9] using hi,
    by simpa only [AwaySeven,Int.cast_sub,Int.cast_pow,hz7] using hj⟩

theorem universal (h0 : n≠0) (hn : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) (M : ℕ) :
    ∃ z d : ℤ, (M:ℤ)<z ∧ n=z^3+d ∧ Noncube d ∧
      ∀ m : ℤ, m≠0 → ∃ r s t : ℤ, norm d r s t=n ∧ t≠0 ∧ s≠0 ∧ H t s d≠0 ∧
        n*m∣r-z ∧ Primitive n d m s t ∧ Everywhere d r s t d := by
  obtain ⟨z,d,hz,h,hd,h9,h7⟩ := choose_shift h0 hn M
  exact ⟨z,d,hz,h,hd,fun _ hm => fixed_shift hd h hm h9 h7⟩

theorem integral {d r s t p q f w : ℤ} (hd : Noncube d) (hn : norm d r s t=n)
    (h : Point d r s t p q f w) : SumOfThreeCubes.IsSumOfThreeCubes n :=
  (point_iff.mp h).sufficient (fun e => hd 0 (by rw [e];ring)) hn

#print axioms universal
#print axioms integral
end ThreeCubesResearch.ReciprocalPlane.Turn
