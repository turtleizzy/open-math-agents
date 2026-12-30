import Dec30VTReadout

/-! The exact signed criterion can require an arbitrarily long independent prefix.
All the local data and independence are attainable without an early-hit hypothesis. -/
namespace ThreeCubesResearch.VT.Index

open NX.Toric PellGrid Monitor SumOfThreeCubes

set_option maxHeartbeats 1800000

variable {n : ℤ} {P : Test} (s : Seed n P) {L a j i l : ℕ}

theorem back_mark (h : j=i+l) :
    markAt (back s j) i=markAt s l := by
  let g := point (back s j) i
  have x := g.x
  have y := g.y
  rw [back_walk s j i l h] at x y
  obtain ⟨a,_,c⟩ := unique s (j:=l) g.mixed.row.level x y
  change g.a*g.c^2=_
  rw [a,c]
  rfl

theorem back_private (h : Private s a (L+1)) :
    Private (back s (a+L)) 0 (L+1) := by
  intro i y
  obtain ⟨p,k,t,g⟩ := h (L-i) (by omega)
  rw [zero_add,back_mark s (l:=a+(L-i)) (by omega)]
  refine ⟨p,k,t,?_⟩
  intro j w q
  rw [zero_add,back_mark s (l:=a+(L-j)) (by omega)]
  exact g _ (by omega) (by omega)

theorem choose_private (J L : ℕ) : ∃ a : ℕ, J≤a ∧ Private s a (L+1) := by
  have h : ∃ a M : ℕ, 0<M ∧ ∀ j : ℕ, J≤a+M*j := ⟨J,1,by decide,by simp⟩
  obtain ⟨a,M,_,t⟩ := many s (G:=fun a => J≤a) h (L+1)
  exact ⟨_,t 0⟩

theorem shift : ∃ u : Seed n P, Private u 0 (L+1) ∧ (Found s → Fast u) := by
  by_cases q : Found s
  · obtain ⟨j,h⟩ := q
    obtain ⟨a,y,v⟩ := choose_private s j L
    refine ⟨_,back_private s v,fun _ => (fast_iff _).mpr ?_⟩
    exact ⟨a+L-j,(back_clear s (a+L) _ j (by omega)).mpr h⟩
  obtain ⟨a,_,v⟩ := choose_private s 0 L
  exact ⟨_,back_private s v,fun t => False.elim (q t)⟩

def Independent (n : ℤ) (L : ℕ) :=
  ∃ s : Seed n (Full (3*n)), Private s 0 (L+1) ∧ Fast s

theorem independent_iff : Independent n L ↔ Change n L := by
  constructor
  · rintro ⟨s,h,u⟩
    refine ⟨s,?_,u⟩
    intro j y
    simpa using Private.not_clear s h (show j<L+1 by omega)
  rintro ⟨s,_,v⟩
  obtain ⟨u,h,f⟩ := shift (L:=L) s
  exact ⟨u,h,f ((fast_iff s).mp v)⟩

def Target (n : ℤ) (L : ℕ) :=
  (∃ x y : ℤ, x^3+y^3=n) ∨ Bounded n ∨
  ∃ g m : ℤ, 0<g ∧ n=g^3*m ∧ Independent m L

theorem signed_iff (n : ℤ) (L : ℕ) : Target n L ↔ IsSumOfThreeCubes n := by
  simpa only [Goal,Target,independent_iff] using signed n L

theorem remaining (L : ℕ) :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) ↔
    ∀ n : ℤ, Allowed n → Target n L := by
  simpa only [Goal,Target,independent_iff] using criterion L

def Branch :=
  ∀ (f : ℕ → ℕ), Universal f → ∀ k : ℕ, bound s≤f k → ∀ t L : ℕ,
    ∃ a M N : ℕ, 0<N ∧ ∀ j : ℕ, Window s f k t (a+N*j) M L

theorem branch : Branch s :=
  fun _ r _ h t L => window s r h t L

theorem supply (h : Allowed n) (L : ℕ) :
    ∃ c : ℤ, n∣c-1 ∧ IsCoprime c (3*n) ∧ (¬Twelve n → c=1) ∧
    ∃ s : Seed n (Scaled (3*n) c), Private s 0 (L+1) ∧ Branch s := by
  obtain ⟨c,e,k,g,s,_⟩ := PellGrid.level h.1 h.2
  obtain ⟨u,p,_⟩ := shift (L:=L) s
  exact ⟨c,e,k,g,u,p,branch u⟩

theorem full (h : Allowed n) (u : ¬Twelve n) (L : ℕ) :
    ∃ s : Seed n (Full (3*n)), Private s 0 (L+1) ∧ Branch s := by
  obtain ⟨c,_,_,g,s⟩ := supply h L
  rw [g u,scale_one] at s
  exact s

#print axioms signed_iff
#print axioms remaining
#print axioms supply
#print axioms full

end ThreeCubesResearch.VT.Index
