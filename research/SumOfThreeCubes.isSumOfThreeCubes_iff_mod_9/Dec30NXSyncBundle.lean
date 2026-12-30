import Dec30NXSyncSeed

/-! An unbounded sequence of common cube roots for the entire prescribed list. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

variable {m n B D H s : ℤ} {T : Eis} {ι : Type*} [Fintype ι]

theorem bundle (h : Positive n) (hb : B≠0) (hb3 : 3*n∣B) (hm : m≠0) (c : IsCoprime B m)
    (j : IsCoprime T.norm m) (e : s^3+T.norm ≡ n [ZMOD m])
    (X : ι → Eis) (p : ∀ i, Target n m s (X i)) (H : ℤ) (d : D≠0) :
    ∃ R : ι → Eis, (∀ i, Fixes n m B D H (X i) (R i)) ∧
      Pairwise (fun i k => IsCoprime (R i).norm (R k).norm) ∧
      ∀ L : ℤ, ∃ z : ℤ, ∃ Y : Eis, L < |z| ∧ s ≡ z [ZMOD m] ∧ EqE m T Y ∧
        (1:ℤ) ≡ mark Y [ZMOD B] ∧ z^3+Y.norm=n ∧
        ∀ i, ∃ A : Eis, R i*A=Y ∧ EqE m (X i) A ∧ (R i).norm ≡ mark A [ZMOD B*m] ∧
          z^3+(R i).norm*A.norm=n := by
  classical
  obtain ⟨R,r,f⟩ := prepare hb hb3 hm c j e X p H d
  refine ⟨R,fun i => (r i).1,f,?_⟩
  intro L
  let P := ∏ i, R i
  have a (i) := (r i).1.1
  have b (i) := (r i).1.2.2.1
  have v (i) := (r i).1.2.2.2.2.2
  have rp : EqE (B^25) 1 P := eq_prod _ _ a
  have u : IsCoprime P.norm m := by
    rw [show P=∏ i, R i by rfl,map_prod]
    exact IsCoprime.prod_left (fun i _ => b i)
  obtain ⟨Y,z,g,y,k,t,l⟩ := bind_all h hb hb3 hm c j e rp u (accepts_prod _ _ v) L
  have q : (1:ℤ) ≡ mark (P*Y) [ZMOD B] := by
    have z0 := ((rp.of_dvd (dvd_pow_self _ (by decide))).mul_right Y).mark'
    exact g.trans (by simpa using z0)
  refine ⟨z,P*Y,l,k,y,q,t,?_⟩
  intro i
  let A := (∏ j ∈ Finset.univ.erase i, R j)*Y
  have l1 : R i*A=P*Y := by
    rw [show A=(∏ j ∈ Finset.univ.erase i, R j)*Y by rfl,←mul_assoc,
      Finset.mul_prod_erase _ R (Finset.mem_univ i)]
  have l2 : EqE m (X i) A := unique (b i) (by rw [l1]; exact (r i).2.trans y)
  have l3 : (R i).norm ≡ mark A [ZMOD m] := (r i).1.2.1.trans l2.mark'
  have l4 := (a i).of_dvd (dvd_pow_self _ (by decide : 25≠0))
  have l5 : mark A ≡ mark (P*Y) [ZMOD B] := by simpa [l1] using (l4.mul_right A).mark'
  have l6 : (1:ℤ) ≡ (R i).norm [ZMOD B] := by simpa using l4.norm
  exact ⟨A,l1,l2,merge c ((l6.symm.trans q).trans l5.symm) l3,by rw [←map_mul,l1,t]⟩

#print axioms bundle

end Sync

end ThreeCubesResearch.NX
