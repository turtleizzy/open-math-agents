import Dec30VTInverse

/-! An exact signed reduction using a small gcd at any one coordinate. The height of the other
two coordinates and the number of Pell steps are unrestricted. -/
namespace ThreeCubesResearch.VT.Menu

open NX.Toric Monitor SumOfThreeCubes

set_option maxHeartbeats 1900000

variable {n a b c d : ℤ} {G t : ℕ} {f : ℕ → ℕ}

theorem Pass.turn (h : Pass f t a b c) : Pass f t b c a := by
  intro i l
  obtain ⟨x,p,q,r⟩ := h i l
  exact ⟨x,q,r,p⟩

theorem Cubes.turn (h : Cubes a b c) : Cubes b c a := by
  obtain ⟨x,y,z,p,q,r⟩ := h
  exact ⟨y,z,x,q,r,p⟩

theorem turn (p : Row n a b c d) (q : Primitive a b c) :
    Row n b c a d ∧ Primitive b c a := by
  obtain ⟨x,y,z,h⟩ := q
  exact ⟨⟨by linear_combination p.level,by linear_combination p.cube⟩,
    ⟨y,z,x,by linear_combination h⟩⟩

theorem detect (z : Universal f) (u : Reject n G f t) (q : Row n a b c d)
    (p : Primitive a b c) (dn : d≠0) (l : Cheap G a b c d) (h : Pass f t a b c) :
    Cubes a b c := by
  obtain ⟨q₁,p₁⟩ := turn q p
  rcases l with i|i|i
  · exact (solve z u q₁ p₁ dn i h.turn).turn.turn
  · obtain ⟨q₂,p₂⟩ := turn q₁ p₁
    exact (solve z u q₂ p₂ dn i h.turn.turn).turn
  exact solve z u q p dn i h

theorem gate (n : ℤ) (G B t : ℕ) (h : 2*fee n G+1<3^(t+1)) :
    ∃ f : ℕ → ℕ, f 0=B ∧ Universal f ∧
      ∀ a b c d : ℤ, Row n a b c d → Primitive a b c → d≠0 →
        (Cheap G a b c d ∨ d.natAbs^2≤G^3) → Pass f t a b c → Cubes a b c := by
  obtain ⟨f,w,r,z⟩ := test n G B t h
  refine ⟨f,w,r,?_⟩
  intro a b c d q p dn l
  exact detect r z q p dn (l.elim id (low p dn))

def Early (n : ℤ) :=
  ∃ G B t : ℕ, 2*fee n G+1<3^(t+1) ∧
    ∀ f : ℕ → ℕ, B≤f 0 → Universal f →
      ∃ a b c d : ℤ, Row n a b c d ∧ Primitive a b c ∧ d≠0 ∧
        Cheap G a b c d ∧ Pass f t a b c

theorem early_iff : Early n ↔ Good n := by
  constructor
  · rintro ⟨G,B,t,h,u⟩
    obtain ⟨f,v,r,z⟩ := gate n G B t h
    obtain ⟨a,b,c,d,q,p,dn,l,w⟩ := u f v.ge r
    obtain ⟨x,y,_,e,k,_⟩ := z _ _ _ _ q p dn (.inl l) w
    have yn : y≠0 := by
      intro s
      exact (q.nz dn).2.1 (by rw [k,s];decide)
    refine ⟨a,b,c,d,q,p,dn,(x:ℚ)/y,?_⟩
    rw [e,k]
    push_cast
    field_simp
  rintro ⟨a,b,c,d,q,p,z,l⟩
  obtain ⟨x,y,u,e,k,w⟩ := q.ratio z p l
  let G := Int.gcd d c
  obtain ⟨t,h⟩ := pow_unbounded_of_one_lt (2*fee n G+1) (by decide : 1<(3:ℕ))
  refine ⟨G,a.natAbs+b.natAbs+c.natAbs,t,by rw [pow_succ];omega,?_⟩
  intro f g r
  refine ⟨a,b,c,d,q,p,z,.inr (.inr le_rfl),?_⟩
  intro i _
  obtain ⟨an,bn,cn⟩ := q.nz z
  rw [e,k,w] at g ⊢
  exact ⟨1,Index.late_initial r (by intro y;exact an (by simp [e,y])) (by omega) _,
    Index.late_initial r (by intro y;exact bn (by simp [k,y])) (by omega) _,
    Index.late_initial r (by intro y;exact cn (by simp [w,y])) (by omega) _⟩

def Goal (n : ℤ) :=
  (∃ x y : ℤ, x^3+y^3=n) ∨ ∃ g m : ℤ, 0<g ∧ n=g^3*m ∧ Early m

theorem signed (n : ℤ) : Goal n ↔ IsSumOfThreeCubes n := by
  have e : Goal n ↔ ∃ x y z : ℤ, x^3+y^3+z^3=n := by
    simpa only [Goal,early_iff] using (NX.Toric.criterion n).symm
  exact e.trans ⟨fun ⟨x,y,z,h⟩ => ⟨x,y,z,h.symm⟩,fun ⟨x,y,z,h⟩ => ⟨x,y,z,h.symm⟩⟩

theorem remaining :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) ↔
    ∀ n : ℤ, Index.Allowed n → Goal n := by
  constructor
  · exact fun h n z => (signed n).mpr ((h n).mpr z.2)
  intro h n
  refine ⟨mod_9_of_isSumOfThreeCubes n,fun u => ?_⟩
  by_cases z : n=0
  · exact ⟨0,0,0,by simp [z]⟩
  exact (signed n).mp (h n ⟨z,u⟩)

#print axioms gate
#print axioms early_iff
#print axioms signed
#print axioms remaining

end ThreeCubesResearch.VT.Menu
