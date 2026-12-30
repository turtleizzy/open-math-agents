import Dec30NXSyncBundle

/-! Restoring the common sign across the entire list of target pairs. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

variable {m n B D H s σ : ℤ} {X T : Eis} {ι : Type*} [Fintype ι]

def Matches (n σ m B D H : ℤ) (X R : Eis) : Prop :=
  EqE (B^25) 1 R ∧ σ*R.norm ≡ mark X [ZMOD m] ∧ IsCoprime R.norm m ∧ IsCoprime R.norm D ∧
  |H|<R.norm ∧ Admits n R.norm

def Together (n σ m B D H s : ℤ) (T : Eis) (X : ι → Eis) : Prop :=
  ∃ R : ι → Eis, (∀ i, Matches n σ m B D H (X i) (R i)) ∧
    Pairwise (fun i k => IsCoprime (R i).norm (R k).norm) ∧
    ∀ L : ℤ, ∃ z : ℤ, ∃ Y : Eis, L < |z| ∧ s ≡ z [ZMOD m] ∧ EqE m T Y ∧
      σ ≡ mark Y [ZMOD B] ∧ z^3+σ*Y.norm=n ∧
      ∀ i, ∃ A : Eis, R i*A=Y ∧ EqE m (X i) A ∧ σ*(R i).norm ≡ mark A [ZMOD B*m] ∧
        z^3+σ*(R i).norm*A.norm=n

theorem neg_norm (A : Eis) : (-A).norm=A.norm := by
  rw [norm_formula,norm_formula]
  simp only [re_neg,im_neg]
  ring

theorem neg_mark (A : Eis) : mark (-A)= -mark A := by
  simp [mark]
  ring

theorem neg_target (p : Target n m s X) : Target (-n) m (-s) (-X) := by
  unfold Target at *
  rw [neg_norm,neg_mark,show (-s)^3+ -mark X*X.norm = -(s^3+mark X*X.norm) by ring]
  exact p.neg

theorem neg_match {R : Eis} (p : Fixes (-n) m B D H (-X) R) :
    Matches n (-1) m B D H X R := by
  obtain ⟨a,b,c,d,e,f⟩ := p
  refine ⟨a,by simpa [neg_mark] using b.neg,c,d,e,?_⟩
  intro p hp v
  obtain ⟨x,h⟩ := f p hp v
  exact ⟨-x,by rw [show (-x)^3= -(x^3) by ring,h,Int.cast_neg,neg_neg]⟩

theorem negative (h : Positive (-n)) (hb : B≠0) (hb3 : 3*n∣B) (hm : m≠0) (c : IsCoprime B m)
    (j : IsCoprime T.norm m) (e : s^3+(-1)*T.norm ≡ n [ZMOD m])
    (X : ι → Eis) (p : ∀ i, Target n m s (X i)) (H : ℤ) (d : D≠0) :
    Together n (-1) m B D H s T X := by
  have l : (-s)^3+(-T).norm ≡ -n [ZMOD m] := by
    rw [neg_norm,show (-s)^3+T.norm = -(s^3+(-1)*T.norm) by ring]
    exact e.neg
  obtain ⟨R,b,f,q⟩ := bundle h hb (by simpa using hb3) hm c (by simpa [neg_norm] using j) l
    (fun i => -X i) (fun i => neg_target (p i)) H d
  refine ⟨R,fun i => neg_match (b i),f,?_⟩
  intro L
  obtain ⟨z,Y,u,v,r,k,t,a⟩ := q L
  refine ⟨-z,-Y,by simpa using u,by simpa using v.neg,?_,by rw [neg_mark]; exact k.neg,
    by rw [neg_norm]; linear_combination -t,?_⟩
  · exact ⟨by simpa using r.re.neg,by simpa using r.im.neg⟩
  intro i
  obtain ⟨A,x,y,g,o⟩ := a i
  exact ⟨-A,by rw [mul_neg,x],⟨by simpa using y.re.neg,by simpa using y.im.neg⟩,
    by simpa [neg_mark] using g.neg,by rw [neg_norm];linear_combination -o⟩

#print axioms negative

end Sync

end ThreeCubesResearch.NX
