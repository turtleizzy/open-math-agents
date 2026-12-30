import Dec30NXCommonPatch

/-! The global conclusion for any fixed finite list with a congruence model at every prime power. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Eis} {n m B : ℤ} {goal : ι → ℤ}

theorem globalize (hb : B≠0) (t : 3*n∣B) (l : (whole U).norm∣B) (d : Model n (B^30) U goal) :
    Simultaneous n 1 B (fun i => (U i).norm) goal := by
  obtain ⟨Z,W,z,R,g⟩ := d
  have h3 := (dvd_mul_right _ _).trans t
  choose V a b using fun i => Sync.realize (g.image i) hb h3
  obtain ⟨S,v,w⟩ := Sync.realize g.start hb h3
  have k := pow_dvd_pow B (by decide : 25≤30)
  have e := dvd_pow_self B (by decide : 25≠0)
  have r := e.trans k
  have q := (g.factor.of_dvd k).trans ((whole_eq a).mul v)
  refine patch hb t l (S:=z) (fun p hp i => g.root p hp (i.trans r)) ?_ ?_ ?_ b w ?_ ?_
  · intro p hp i j
    have x := q.norm.of_dvd ((pow_dvd_pow_of_dvd i (1+1)).trans
      (pow_dvd_pow _ (by decide : 1+1≤25)))
    exact g.norm p hp (i.trans r) (x.dvd_iff.mpr j)
  · exact (g.eqn.of_dvd k).trans ((q.mul_left _).norm.sub_left _)
  · exact (g.mark_one.of_dvd r).trans ((q.of_dvd e).mul_left _).mark'
  · intro i
    exact Sync.transfer (restrict (g.unit i) (dvd_refl _) r) ((a i).of_dvd e)
  intro i
  exact aim_transfer ((show _ ≡ _ [ZMOD B^30] from g.aim i).of_dvd r)
    ((a i).of_dvd e) ((q.of_dvd e).mul_left _)

theorem from_models (nz : n≠0) (hm : m≠0) (l : (whole U).norm≠0)
    (f : ∀ p : ℕ, [Fact p.Prime] → ∀ k : ℕ, k≠0 → Model n ((p:ℤ)^k) U goal) :
    Simultaneous n 1 m (fun i => (U i).norm) goal := by
  let B := (3*n*m*(whole U).norm).natAbs
  have b : B≠0 := Int.natAbs_ne_zero.mpr (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by decide) nz) hm) l)
  have t : 3*n∣(B:ℤ) := Int.dvd_natAbs.mpr (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have j : m∣(B:ℤ) := Int.dvd_natAbs.mpr (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have v : (whole U).norm∣(B:ℤ) := Int.dvd_natAbs.mpr (dvd_mul_left _ _)
  have d := model_all f (B^30) (pow_ne_zero _ b)
  rw [Nat.cast_pow] at d
  intro L
  obtain ⟨z,i,⟨Y,p,y⟩,q⟩ := globalize (by exact_mod_cast b) t v d L
  refine ⟨z,i,⟨Y,p.of_dvd j,y⟩,?_⟩
  intro u
  obtain ⟨A,a,e⟩ := q u
  exact ⟨A,a.of_dvd j,e⟩

#print axioms from_models

end Common

end ThreeCubesResearch.NX
