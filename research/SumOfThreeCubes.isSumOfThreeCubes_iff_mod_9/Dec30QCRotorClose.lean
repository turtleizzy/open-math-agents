import Dec30QCRotorScale

/-! Finite regions testing enough characters suffice for a uniform approximate torsion bound. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


theorem Good.close (P : Base) (C : ℝ) (he : 0 < ε) : ∃ m : ℕ, 0 < m ∧ ∃ N : ℕ,
    ∀ x y, Law P x → Law P y →
      (∀ g : G, (∀ i, -g i ≤ (N:ℤ)) → Match C (Real.exp (P.w g)) (x (-g)) (y g)) →
      ‖m • x 0‖ < ε := by
  obtain ⟨m,hm,h⟩ := Good.uniform P C
  refine ⟨m,hm,?_⟩
  by_contra! bad
  choose u v hu hv ht hn using bad
  obtain ⟨⟨x,y⟩,l,hl,hlm⟩ := CompactSpace.tendsto_subseq (fun i => (u i, v i))
  have hx : Tendsto (u ∘ l) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hlm
  have hy : Tendsto (v ∘ l) atTop (𝓝 y) := (continuous_snd.tendsto _).comp hlm
  have test : Test P C x y := by
    apply Test.limit hx hy
    intro g
    have e : ∀ᶠ j in atTop, ∀ i, -g i ≤ (l j:ℤ) := by
      rw [eventually_all]
      intro i
      filter_upwards [hl.tendsto_atTop.eventually (eventually_ge_atTop (-g i).toNat)]
        with j hj
      change (-g i).toNat ≤ l j at hj
      omega
    exact e.mono fun j hj => ht _ g hj
  have z := h x ⟨Law.limit (fun i => hu _) hx, y, Law.limit (fun i => hv _) hy, test⟩
  have ne : ε ≤ ‖(m • x) 0‖ := ge_of_tendsto
    ((tendsto_pi_nhds.mp hx 0).const_smul m).norm (Eventually.of_forall fun i => hn _)
  rw [z, Pi.zero_apply,norm_zero] at ne
  exact he.not_ge ne

theorem Input.close (P : Base) (C : ℤ) (H : ℕ) (he : 0 < ε)
    (hC : 0 ≤ C) (hH : 1 ≤ H) : ∃ m : ℕ, 0 < m ∧ ∃ N : ℕ,
    ∀ {Y : ℕ} [NeZero (Y^4 : ℕ)] {w z : ℤ},
      Input P C Y w z → ∀ h : Free P (Y^4), 0 < Y → ∀ c : V,
      (∀ i, N ≤ c i) → Y ≤ P.prod c → P.prod c ≤ H*Y →
      ‖m • ch h w (-up c)‖ < ε := by
  obtain ⟨m,hm,N,hn⟩ := Good.close P ((C:ℝ)*H) he
  refine ⟨m,hm,N,?_⟩
  intro Y _ w z f h hY c hc lo hi
  let x := sh (-up c) (ch h w)
  let y := sh (up c) (ch h z)
  suffices ‖m • x 0‖ < ε by simpa [x,sh]
  apply hn _ y ((ch_law h _).shift _) ((ch_law h _).shift _)
  intro g hg
  let v : V := fun i => (g i + c i).toNat
  apply f.test h hY hC hH lo hi (v:=v)
  ext i
  simp only [v,up,Pi.add_apply]
  have := hg i
  have := hc i
  omega

#print axioms Good.close
#print axioms Input.close

end
end Rotor

end ThreeCubesResearch.QC
