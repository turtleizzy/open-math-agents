import Dec30NXSyncFiber

/-! Matching a given finite list of local pair sums by norms of pairwise coprime factors. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

variable {m n B D H s : ℤ} {X T : Eis} {ι : Type*} [Fintype ι]

def Target (n m s : ℤ) (X : Eis) : Prop := s^3+mark X*X.norm ≡ n [ZMOD m]

theorem get_quotient (e : s^3+T.norm ≡ n [ZMOD m]) (j : IsCoprime T.norm m)
    (p : Target n m s X) :
    ∃ U : Eis, EqE m (U*X) T ∧ IsCoprime U.norm m ∧ U.norm ≡ mark X [ZMOD m] := by
  unfold Target at p
  have f : T.norm ≡ mark X*X.norm [ZMOD m] := by
    obtain ⟨v,t⟩ := (e.trans p.symm).dvd
    exact Int.modEq_iff_dvd.mpr ⟨v,by linear_combination t⟩
  have g := (cop_transfer f j).of_mul_left_right
  obtain ⟨U,b,l⟩ := quotient g j
  rw [mul_comm] at b
  have k := b.norm.trans f
  rw [map_mul,mul_comm,mul_comm (mark X)] at k
  exact ⟨U,b,l,cancel g k⟩

def Fixes (n m B D H : ℤ) (X R : Eis) : Prop :=
  EqE (B^25) 1 R ∧ R.norm ≡ mark X [ZMOD m] ∧ IsCoprime R.norm m ∧ IsCoprime R.norm D ∧
  |H|<R.norm ∧ Admits n R.norm

theorem prepare (hb : B≠0) (hb3 : 3*n∣B) (hm : m≠0) (c : IsCoprime B m)
    (j : IsCoprime T.norm m) (e : s^3+T.norm ≡ n [ZMOD m])
    (X : ι → Eis) (p : ∀ i, Target n m s (X i)) (H : ℤ) (d : D≠0) :
    ∃ R : ι → Eis, (∀ i, Fixes n m B D H (X i) (R i) ∧ EqE m (R i*X i) T) ∧
      Pairwise (fun i k => IsCoprime (R i).norm (R k).norm) := by
  choose U a b f using fun i => get_quotient e j (p i)
  obtain ⟨R,l,q⟩ := family hb hb3 hm c U b H d Finset.univ
  refine ⟨R,?_,fun i k => q i (Finset.mem_univ _) k (Finset.mem_univ _)⟩
  intro i
  obtain ⟨u,v⟩ := l i (Finset.mem_univ _)
  exact ⟨⟨u.base,u.goal.norm.symm.trans (f i),u.unit,v,u.large,u.admits⟩,
    (u.goal.symm.mul_right _).trans (a i)⟩

#print axioms prepare

end Sync

end ThreeCubesResearch.NX
