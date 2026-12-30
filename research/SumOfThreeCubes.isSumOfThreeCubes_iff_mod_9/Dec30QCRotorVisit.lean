import Dec30QCRotorPeriod

/-! Return limits with weight tending to zero. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


def orbit (P : Base) (k : ℕ) (x : X) : Set (ℝ × X) :=
  Set.range fun a : G => (P.w (k • a), sh (k • a) x)

def Vis (P : Base) (k : ℕ) (x y : X) : Prop := ((0:ℝ),y) ∈ closure (orbit P k x)

theorem Vis.closed (P : Base) (k : ℕ) (x : X) : IsClosed {y | Vis P k x y} :=
  isClosed_closure.preimage (show Continuous (fun y : X => ((0:ℝ),y)) by fun_prop)

theorem Vis.refl (P : Base) (k : ℕ) (x : X) : Vis P k x x :=
  subset_closure ⟨0,by simp⟩

theorem Vis.seq (h : Vis P k x y) : ∃ u : ℕ → G,
    Tendsto (fun i => P.w (k • u i)) atTop (𝓝 0) ∧
    Tendsto (fun i => sh (k • u i) x) atTop (𝓝 y) := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp h
  choose u hu using hf
  have e : f = fun i => (P.w (k • u i), sh (k • u i) x) :=
    funext fun i => (hu i).symm
  rw [e] at ht
  exact ⟨u,(continuous_fst.tendsto _).comp ht,(continuous_snd.tendsto _).comp ht⟩

theorem Vis.of_seq (u : ℕ → G) (hu : Tendsto (fun i => P.w (k • u i)) atTop (𝓝 0))
    (hv : Tendsto (fun i => sh (k • u i) x) atTop (𝓝 y)) : Vis P k x y :=
  mem_closure_iff_seq_limit.mpr ⟨_,fun i => ⟨u i,rfl⟩,hu.prodMk_nhds hv⟩

theorem Vis.law (h : Vis P k x y) (hx : Law P x) : Law P y := by
  obtain ⟨u,_,hu⟩ := h.seq
  intro a i
  have ht := tendsto_pi_nhds.mp hu
  have he := ht (a+Rotor.ax i 1)
  simp only [fun j => hx.shift (k • u j) a i] at he
  exact tendsto_nhds_unique he ((ht a).const_smul _)

theorem Vis.trans (h : Vis P k x y) (e : Vis P k y z) : Vis P k x z := by
  suffices sub : orbit P k y ⊆ closure (orbit P k x) from
    closure_minimal sub isClosed_closure e
  rintro _ ⟨a,rfl⟩
  let f : ℝ × X → ℝ × X := fun z => (P.w (k • a) + z.1, sh (k • a) z.2)
  have hc : Continuous f := by
    refine (continuous_const.add continuous_fst).prodMk (continuous_pi fun b => ?_)
    exact (continuous_apply (b + k • a)).comp continuous_snd
  have hm : Set.MapsTo f (orbit P k x) (orbit P k x) := by
    rintro _ ⟨b,rfl⟩
    exact ⟨a+b,by simp only [f,smul_add,map_add,sh_sh]⟩
  have hh := hm.closure hc h
  simpa [f] using hh

theorem Vis.stride (h : Vis P (k*m) x y) : Vis P k x y := by
  apply closure_mono (s:=orbit P (k*m) x) _ h
  rintro _ ⟨a,rfl⟩
  exact ⟨m • a,by simp only [mul_smul]⟩

theorem Vis.translate (h : Vis P k x y) (e : Period k z) (n : ℕ) :
    Vis P k (x+n • z) (y+n • z) := by
  obtain ⟨u,h1,h2⟩ := h.seq
  refine Vis.of_seq u h1 ?_
  simp only [sh_add, sh_nsmul, e _]
  exact h2.add tendsto_const_nhds

#print axioms Vis.trans
#print axioms Vis.translate

theorem Law.limit {f : ℕ → X} (hf : ∀ n, Law P (f n))
    (hu : Tendsto f atTop (𝓝 y)) : Law P y := by
  intro a i
  have ht := tendsto_pi_nhds.mp hu
  have he := ht (a+Rotor.ax i 1)
  simp only [fun j => hf j a i] at he
  exact tendsto_nhds_unique he ((ht a).const_smul _)

#print axioms Vis.seq

end
end Rotor

end ThreeCubesResearch.QC
