import Dec30NXCommonModel

/-! Combining all local norm and rotation conditions by the Chinese remainder theorem. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Eis} {n m l : ℤ} {goal : ι → ℤ}

theorem Model.mul (a : Model n m U goal) (b : Model n l U goal) (c : IsCoprime m l) :
    Model n (m*l) U goal := by
  obtain ⟨X,Y,x,P,u⟩ := a
  obtain ⟨A,D,d,Q,v⟩ := b
  obtain ⟨Z,r,t⟩ := EqE.crt' (c.pow (m:=2) (n:=2)) X A
  obtain ⟨z,i,j⟩ := crt (c.pow (m:=3) (n:=3)) x d
  obtain ⟨W,g,h,f⟩ := Sync.image_merge c u.start v.start
  choose R k q e using fun a => Sync.image_merge c (u.image a) (v.image a)
  have r' := r.of_dvd (dvd_pow_self _ (by decide))
  have t' := t.of_dvd (dvd_pow_self _ (by decide))
  have i' := i.of_dvd (dvd_pow_self _ (by decide))
  have j' := j.of_dvd (dvd_pow_self _ (by decide))
  refine ⟨Z,W,z,R,bound_merge u.root v.root i j,bound_merge u.norm v.norm r.norm t.norm,?_,?_,?_,
    f,fun a => (Sync.transfer (u.unit a) (k a)).mul_right (Sync.transfer (v.unit a) (q a)),e,?_⟩
  · exact EqE.joint c ((r'.symm.trans u.factor).trans ((whole_eq k).mul g))
      ((t'.symm.trans v.factor).trans ((whole_eq q).mul h))
  · exact merge c (u.mark_one.trans (r'.mul_left _).mark')
      (v.mark_one.trans (t'.mul_left _).mark')
  · exact merge c (((i'.symm.pow 3).trans u.eqn).trans ((r'.mul_left _).norm.sub_left _))
      (((j'.symm.pow 3).trans v.eqn).trans ((t'.mul_left _).norm.sub_left _))
  intro a
  exact merge c (aim_transfer (u.aim a) (k a) (r'.mul_left _))
    (aim_transfer (v.aim a) (q a) (t'.mul_left _))

theorem model_all (i : ∀ p : ℕ, [Fact p.Prime] → ∀ k : ℕ, k≠0 → Model n ((p:ℤ)^k) U goal) :
    ∀ m : ℕ, m≠0 → Model n m U goal := by
  refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_
  · intro p k hp hk _
    let : Fact p.Prime := ⟨hp⟩
    rw [Nat.cast_pow]
    exact i p k hk.ne'
  · exact fun h => (h rfl).elim
  · exact fun _ => by simpa using Model.one n U goal
  intro a b v w c i j _
  rw [Nat.cast_mul]
  exact (i (by omega)).mul (j (by omega))
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa using c))

#print axioms model_all

end Common

end ThreeCubesResearch.NX
