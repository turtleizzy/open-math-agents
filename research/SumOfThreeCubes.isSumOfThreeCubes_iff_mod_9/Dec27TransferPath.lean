import Dec27TransferSector

/-! Changing one primitive factor at a time while keeping the residue and norm fixed. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {P M : ℕ} {b c : ℤ} {X Y : Eis}

def Edge (c : ℤ) (X Y : Eis) :=
  ∃ V A : Eis, Sector c V ∧ X=V*A ∧ Y=star V*A

theorem Edge.mul (e : Edge c X Y) (A : Eis) : Edge c (X*A) (Y*A) := by
  obtain ⟨V,B,h,rfl,rfl⟩ := e
  exact ⟨V,B*A,h,mul_assoc ..,mul_assoc ..⟩

theorem Edge.mul_left (e : Edge c X Y) (A : Eis) : Edge c (A*X) (A*Y) := by
  rw [mul_comm A X,mul_comm A Y]
  exact e.mul A

theorem Rel.conj (e : Rel b X 1) : Rel b (star X) 1 := by
  have h : Rel b (star X) (star (1:Eis)) :=
    ⟨e.1.add (e.2.mul_left (-1)),e.2.neg⟩
  simpa using h

structure Path (b c : ℤ) (P M l : ℕ) (F : ℕ → Eis) : Prop where
  good : Good b P (F 0).norm
  prim : ∀ i, Primitive (F i)
  rel : ∀ i, Rel M (F i) 1
  norm : ∀ i, (F i).norm=(F 0).norm
  edge : ∀ i, i<l → Edge c (F i) (F (i+1))

def extend (V : Eis) (F : ℕ → Eis) : ℕ → Eis
  | 0 => V*F 0
  | i+1 => star V*F i

theorem paths (r : Range b P M) (hc : 1≤c) (Q l : ℕ) :
    ∃ F : ℕ → Eis, Path b c Q M l F := by
  induction l with
  | zero =>
    refine ⟨fun _ => 1,by simpa using Good.one b Q,fun _ => Primitive.one,
      fun _ => Rel.refl _,fun _ => rfl,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ l ih =>
    obtain ⟨F,h⟩ := ih
    obtain ⟨V,g,p,e,w⟩ := sector r hc (max Q (F 0).norm.natAbs)
    have d := (g.separate h.good.pos.ne' (le_max_right ..)).symm
    refine ⟨extend V F,?_,?_,?_,?_,?_⟩
    · rw [extend,map_mul]
      exact (g.weaken (le_max_left _ _)).mul h.good
    · rintro (_|i)
      · exact p.mul (h.prim _) d
      exact p.conj.mul (h.prim i) (by rw [QuadraticAlgebra.norm_star,h.norm];exact d)
    · rintro (_|i)
      · simpa [extend] using e.mul (h.rel 0)
      simpa [extend] using e.conj.mul (h.rel i)
    · rintro (_|i)
      · rfl
      rw [extend,extend,map_mul,map_mul,QuadraticAlgebra.norm_star,h.norm]
    · rintro (_|i) hi
      · exact ⟨V,F 0,w,rfl,rfl⟩
      exact (h.edge i (by omega)).mul_left (star V)

#print axioms paths

end ThreeCubesResearch.ResidualTransfer
