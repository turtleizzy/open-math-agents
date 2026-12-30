import Dec30QCRotorDecay

/-! A closed family with only torsion special points is uniformly torsion. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


def Killed (x : X) : Prop := ∃ m : ℕ, 0 < m ∧ m • x = 0

theorem Killed.special (hx : Killed x) (P : Base) : Special P x := by
  obtain ⟨m,hm,h⟩ := hx
  exact ⟨m,hm,0,by rw [h]; ext; simp [wave]⟩

theorem Killed.apart (hx : Killed x) (hy : Killed y) (hne : x ≠ y) (P : Base) :
    ∀ r, x-y ≠ wave P r := by
  obtain ⟨m,hm,ex⟩ := hx
  obtain ⟨n,hn,ey⟩ := hy
  intro r e
  have kill : (m*n) • wave P r = 0 := by
    rw [← e,smul_sub,mul_smul,mul_smul,ey,smul_zero,smul_comm m n,ex,smul_zero,sub_zero]
  have hr := wave_torsion P (Nat.mul_pos hm hn) kill
  exact hne (sub_eq_zero.mp (by rw [e,hr]; ext; simp [wave]))

variable {E : Set X}
variable (hc : ClosedNear P E) (hs : ∀ x ∈ E, Special P x → Killed x)
include hs

theorem exclude_one : wave P 1 ∉ E := by
  intro he
  obtain ⟨m,hm,e⟩ := hs _ he ⟨1,by decide,1,one_smul _ _⟩
  exact one_ne_zero (wave_torsion P hm e)

include hc

theorem ClosedNear.killed (hx : x ∈ E) : Killed x := by
  by_cases s : Special P x
  · exact hs x hx s
  obtain ⟨y,hy,sy⟩ := Vis.special (hc.law x hx) (k:=1) (by decide)
  obtain ⟨m,hm,em⟩ := hs _ (hc.vis hx hy) sy
  obtain ⟨k,hk,hper⟩ := (hc.law _ (hc.vis hx hy)).period hm em
  obtain ⟨u,hu,hv⟩ := hy.seq
  apply False.elim
  apply exclude_one hs
  apply hc.expand (hc.law y (hc.vis hx hy)) hper hk (f:=fun _ => x)
    (g:=fun n => 1 • u n) (fun _ => hx) hu hv _ (wave_law _ _)
  exact Eventually.of_forall fun _ _ e => s (sy.of_sub e).of_shift

theorem ClosedNear.finite : E.Finite := by
  by_contra h
  let F : ℕ ↪ E := Set.Infinite.natEmbedding E h
  let f : ℕ → X := fun i => F i
  have hf : ∀ i, f i ∈ E := fun i => (F i).property
  obtain ⟨y,hy,u,hu,lim⟩ := hc.compact.tendsto_subseq hf
  have dy := hc.killed hs hy
  obtain ⟨m,hm,em⟩ := dy
  obtain ⟨k,hk,per⟩ := (hc.law _ hy).period hm em
  have sep : ∀ᶠ i in atTop, f (u i) ≠ y := by
    by_cases he : ∃ j, f (u j) = y
    · obtain ⟨j,rfl⟩ := he
      filter_upwards [eventually_ne_atTop j] with i hi h'
      exact hi (hu.injective (F.injective (Subtype.ext h')))
    · exact Eventually.of_forall fun i e => he ⟨i,e⟩
  apply exclude_one hs
  apply hc.expand (hc.law y hy) per hk (f:=f ∘ u) (g:=fun _ => 0)
      (fun j => hf _) (by simp) (by simp only [sh_zero]; exact lim) _ (wave_law _ _)
  filter_upwards [sep] with i hi
  rw [sh_zero]
  exact (hc.killed hs (hf _)).apart (hc.killed hs hy) hi P

theorem ClosedNear.uniform : ∃ m : ℕ, 0 < m ∧ ∀ x ∈ E, m • x = 0 := by
  classical
  let S := (hc.finite hs).toFinset
  have ex (x : X) : ∃ n : ℕ, 0 < n ∧ (x ∈ E → n • x = 0) := by
    by_cases h : x ∈ E
    · obtain ⟨n,hn,e⟩ := hc.killed hs h
      exact ⟨n,hn,fun _ => e⟩
    exact ⟨1,by decide,fun e => (h e).elim⟩
  choose d hd he using ex
  refine ⟨∏ x ∈ S, d x,Finset.prod_pos (fun x _ => hd x), fun x hx => ?_⟩
  obtain ⟨j,hj⟩ := Finset.dvd_prod_of_mem d (show x ∈ S by simpa [S])
  rw [hj,mul_comm,mul_smul,he _ hx,smul_zero]

#print axioms ClosedNear.uniform

end
end Rotor

end ThreeCubesResearch.QC
