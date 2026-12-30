import Dec30QCRotorDifference
import Dec30QCRotorResidue

/-! A restricted return orbit contains a real translate of a torsion point. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


theorem Vis.special (hx : Law P x) (hk : 0 < k) :
    ∃ y : X, Vis P k x y ∧ Special P y := by
  by_contra! none
  have h0 : Law P 0 := by intro a i; simp
  have hsp : Special P 0 := ⟨1,by decide,0,by ext; simp [wave]⟩
  apply none 0 _ hsp
  apply dense_members (A:={y | Vis P k x y}) (Vis.closed P k x).isCompact
    (fun y h => Vis.law h hx) _ h0
  intro a t ε he
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1/ε) (show (1:ℝ) < 2 by norm_num)
  obtain ⟨y,hy,hk0,ho⟩ := P.torsion a m
  obtain ⟨d,hd,hper⟩ := hy.period (by positivity) hk0
  obtain ⟨u,hu⟩ := Vis.string hx hk hy hd hper none (2^m)
  obtain ⟨j,hj,e⟩ := circle_grid (by positivity) ho (t-u a)
  refine ⟨u+j • y,hu j hj.le,?_⟩
  rw [Pi.add_apply, Pi.smul_apply, dist_eq_norm]
  rw [dist_eq_norm, Nat.cast_pow,Nat.cast_ofNat] at e
  have eff : 1 / (2:ℝ)^m < ε :=
    (div_lt_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact (div_lt_iff₀ he).mp hm)
  rw [show u a + j • y a - t = j • y a - (t-u a) by abel]
  exact e.trans_lt eff

theorem Special.stable (hx : Law P x) (hs : Special P x) :
    ∃ k : ℕ, 0 < k ∧ ∀ g : ℕ → G,
      Tendsto (fun n => P.w (k • g n)) atTop (𝓝 0) →
      Tendsto (fun n => sh (k • g n) x) atTop (𝓝 x) := by
  obtain ⟨t,y,rfl,hy,m,hm,hk0⟩ := hs.form hx
  obtain ⟨k,hk,per⟩ := hy.period hm hk0
  refine ⟨k,hk,fun g hg => ?_⟩
  simp only [sh_add, per _, sh_wave]
  refine Tendsto.add ?_ tendsto_const_nhds
  have h : Tendsto (fun i => t * Real.exp (P.w (k • g i))) atTop (𝓝 t) := by
    simpa using hg.rexp.const_mul t
  have hw : Continuous (wave P) := by
    refine continuous_pi fun b => ?_
    exact (AddCircle.continuous_mk' _).comp (continuous_id.mul continuous_const)
  exact (hw.tendsto _).comp h

#print axioms Vis.special
#print axioms Special.stable

end
end Rotor

end ThreeCubesResearch.QC
