import Dec30QCRotorVanishing

/-! Uniform torsion of the backward phase for all limiting pairs at a fixed bound. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


theorem Good.closed (P : Base) (C : ℝ) : ClosedNear P {x | Good P C x} := by
  refine ⟨fun _ h => h.1,?_⟩
  intro f hf g hg u hu
  choose v hv he using fun i => (hf i).2
  obtain ⟨w,l,hl,hw⟩ := CompactSpace.tendsto_subseq (fun i => sh (-(g i)) (v i))
  refine ⟨Law.limit (fun n => (hf n).1.shift _) hu,w,
    Law.limit (fun n => (hv _).shift _) hw,?_⟩
  exact Test.slide (u:= f ∘ l) (v:=v ∘ l) (s:=g ∘ l) (hu.comp hl.tendsto_atTop)
    hw (hg.comp hl.tendsto_atTop) (fun i => he _)

theorem Good.special {C : ℝ} (h : Good P C x) (hs : Special P x) : Killed x := by
  obtain ⟨hx,y,hy,t⟩ := h
  obtain ⟨k,hk,hsx⟩ := hs.stable hx
  obtain ⟨z,hz,sz⟩ := Vis.special hy hk
  obtain ⟨u,hu,hv⟩ := hz.seq
  have tx : Tendsto (fun i => sh (-(k • u i)) x) atTop (𝓝 x) := by
    simpa only [smul_neg] using hsx (fun i => -u i) (by simpa using hu.neg)
  have txz : Test P C x z := Test.slide (u:=fun _ => x) (v:=fun _ => y)
    (s:=fun i => -(k • u i)) tx (by simpa using hv) (by simpa using hu.neg) (fun _ => t)
  exact txz.real hs sz

theorem Good.uniform (P : Base) (C : ℝ) : ∃ m : ℕ, 0 < m ∧ ∀ x, Good P C x → m • x = 0 :=
  (Good.closed P C).uniform (fun _ h => Good.special h)

#print axioms Good.closed
#print axioms Good.special
#print axioms Good.uniform

end
end Rotor

end ThreeCubesResearch.QC
