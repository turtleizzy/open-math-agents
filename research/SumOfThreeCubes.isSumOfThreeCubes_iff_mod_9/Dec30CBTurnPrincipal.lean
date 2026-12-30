import Dec30CBTurnNorm

/-! A binary quadratic form representing one suffices on either of the two starting conics. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2500000

namespace Turn

variable {w n P Q G x y : ℤ}

theorem Anchor.principal (p : Anchor w) (a : p.a=Q*G) (bc : p.b*p.c=Q*P^3)
    (two : 2∣p.a ∨ 2∣p.b*p.c) (u : w∣Q-1)
    (i : (P:ZMod 3)=2) (j : (Q:ZMod 3)=2) (k : (G:ZMod 3)=2)
    (s : form P Q G x y=1) : ∃ e : p.Sol, p.Test e := by
  let r := re P Q G x y
  let t := im P Q G x y
  have h : r^2+p.a*r*t+p.b*p.c*t^2=1 := by
    rw [a,bc,norm_cube,s,one_pow]
  apply p.ordinary h two (nz_three i j k s)
  have m : CubeMod w (-Q*p.c*(r-p.c*t)) := by
    refine ⟨P*Q*x+p.c*y,Int.modEq_of_dvd ⟨-3*p.c*(p.c*y^3+Q^2*x^3),?_⟩⟩
    have l : p.c^2+p.c*(Q*G)+Q*P^3=3*p.c*w := by
      rw [← a,←bc]
      linear_combination p.c*p.row.level
    unfold r t
    rw [compare,l]
    ring
  have uq : Q ≡ 1 [ZMOD w] := (Int.modEq_of_dvd u).symm
  rcases p.cw with g|g
  · have z := uq.neg.mul (Int.modEq_of_dvd g).symm
    have f := m.change (z.mul_right _)
    simpa using f.minus
  have g' : w∣p.c- -1 := by rw [sub_neg_eq_add];exact g
  have z := uq.neg.mul (Int.modEq_of_dvd g').symm
  simpa using m.change (z.mul_right _)

theorem one_mod (h : w%9=4) : (w:ZMod 3)=1 :=
  (show (w:ZMod 3)=((1:ℤ):ZMod 3) from
    (ZMod.intCast_eq_intCast_iff' _ _ _).mpr (by norm_num;omega)).trans (by norm_num)

def firstForm (w : ℤ) := form (-w*v w) (w+1) (w+1)
def secondForm (w : ℤ) := form (-(q w)) (w+1) (64*w^3*(w+1))

theorem first_principal (h : w%9=4) (s : firstForm w x y=1) :
    ∃ e : (first h).Sol, (first h).Test e := by
  refine (first h).principal ?_ ?_ (.inr ?_) ⟨1,by ring⟩ ?_ ?_ ?_ s
  · change (w+1)^2=(w+1)*(w+1)
    ring
  · change v w*w^3*(-(w+1)*v w^2)=_
    ring
  · have j : 2∣w*(w+1) := by
      rcases show 2∣w ∨ 2∣w+1 by omega with i|i
      · exact dvd_mul_of_dvd_left i _
      exact dvd_mul_of_dvd_right i _
    apply j.trans
    exact ⟨-w^2*(v w)^3,by change v w*w^3*(-(w+1)*v w^2)=_;ring⟩
  · unfold v;push_cast;rw [one_mod h];decide
  · push_cast;rw [one_mod h];decide
  push_cast;rw [one_mod h];decide

theorem second_principal (h : w%9=4) (s : secondForm w x y=1) :
    ∃ e : (second h).Sol, (second h).Test e := by
  refine (second h).principal ?_ ?_ (.inl ?_) ⟨1,by ring⟩ ?_ ?_ ?_ s
  · change 64*w^3*(w+1)^2=_
    ring
  · change -(w+1)*q w^2*q w=_
    ring
  · exact ⟨32*w^3*(w+1)^2,by change 64*w^3*(w+1)^2=_;ring⟩
  · unfold q;push_cast;rw [one_mod h];decide
  · push_cast;rw [one_mod h];decide
  push_cast;rw [one_mod h];decide

theorem represented (h : w%9=4) (e : n=3*w ∨ n= -(3*w))
    (i : ∃ x y, firstForm w x y=1 ∨ secondForm w x y=1) :
    Grid n (Full (3*n)) ∧ ∀ bad : Finset ℚ,
      Grid n (fun a b c d => Full (3*n) a b c d ∧ Free bad a c) := by
  obtain ⟨x,y,s|s⟩ := i
  · obtain ⟨f,g⟩ := first_principal h s
    exact g.grid e
  obtain ⟨f,g⟩ := second_principal h s
  exact g.grid e

#check represented
#print axioms Anchor.principal
#print axioms represented

end Turn

end ThreeCubesResearch.Bridge
