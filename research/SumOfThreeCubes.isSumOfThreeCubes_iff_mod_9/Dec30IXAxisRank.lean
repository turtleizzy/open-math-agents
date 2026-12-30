import Mathlib

/-! Nonintegral slopes, local separation of types, and the isolated-point argument. -/
namespace ThreeCubesResearch.IX.Axis

theorem slope_ne (d j : ℕ) (hj : j = 1 ∨ j = 2) (a : ℤ) :
    (a:ℝ) - (j:ℝ) * ((d:ℝ)/2-1/4) ≠ 0 := by
  intro he
  rcases hj with h|h
  · subst j
    norm_num at he
    have hr : ((4*a:ℤ):ℝ) = ((2*(d:ℤ)-1:ℤ):ℝ) := by push_cast; linarith
    have hz : 4*a = 2*(d:ℤ)-1 := by exact_mod_cast hr
    omega
  · subst j
    norm_num at he
    have hr : ((2*a:ℤ):ℝ) = ((2*(d:ℤ)-1:ℤ):ℝ) := by push_cast; linarith
    have hz : 2*a = 2*(d:ℤ)-1 := by exact_mod_cast hr
    omega

theorem affine_finite {ι : Type*} [Finite ι] {d j : ℕ} (hj : j = 1 ∨ j = 2)
    (a : ι → ℤ) (b : ι → ℝ) (s : Set ℝ)
    (h : ∀ t ∈ s, ∃ i, ((a i:ℝ) - (j:ℝ) * ((d:ℝ)/2-1/4)) * t + b i = 0) :
    s.Finite := by
  refine (Set.finite_range fun i => -b i / ((a i:ℝ) - (j:ℝ) * ((d:ℝ)/2-1/4))).subset ?_
  intro t ht
  obtain ⟨i,hi⟩ := h t ht
  refine ⟨i,(div_eq_iff (slope_ne d j hj (a i))).mpr ?_⟩
  linarith

section
variable {X ι : Type*} [TopologicalSpace X] [T1Space X] {s : Set X}

def IsolatedIn (s : Set X) (x : X) : Prop :=
  ∃ u : Set X, IsOpen u ∧ x ∈ u ∧ ∀ y ∈ s, y ∈ u → y = x

theorem isolate_finite {x : X} {u : Set X} (ho : IsOpen u) (hx : x ∈ u)
    (hf : (s ∩ u).Finite) : IsolatedIn s x := by
  refine ⟨u \ ((s ∩ u) \ {x}),ho.sdiff (hf.sdiff.isClosed),⟨hx,?_⟩,?_⟩
  · intro h
    exact h.2 rfl
  · intro y hy hu
    by_contra h
    exact hu.2 ⟨⟨hy,hu.1⟩,h⟩

theorem sparse {c : X → ι} [Finite ι]
    (hf : ∀ x ∈ s, IsolatedIn {y ∈ s | c y = c x} x)
    (t : Set X) (ht : t ⊆ s) (hne : t.Nonempty) :
    ∃ x ∈ t, IsolatedIn t x := by
  classical
  let _ := Fintype.ofFinite ι
  suffices he : ∀ B : Finset ι, ∀ u : Set X, u ⊆ s → u.Nonempty →
      (∀ x ∈ u, c x ∈ B) → ∃ x ∈ u, IsolatedIn u x from
    he Finset.univ t ht hne (fun _ _ => Finset.mem_univ _)
  intro B
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    intro u hus hun hub
    obtain ⟨x,hx⟩ := hun
    obtain ⟨w,hwo,hwx,hwy⟩ := hf x (hus hx)
    by_cases h : (u ∩ (w \ {x})).Nonempty
    · have hh : B.erase (c x) ⊂ B := Finset.erase_ssubset (hub x hx)
      obtain ⟨y,hy,V,hVo,hVy,hV⟩ := ih (B.erase (c x)) hh (u ∩ (w \ {x}))
        (fun _ h => hus h.1) h (by
          intro z hz
          refine Finset.mem_erase.mpr ⟨?_,hub z hz.1⟩
          intro hzx
          exact hz.2.2 (hwy z ⟨hus hz.1,hzx⟩ hz.2.1))
      exact ⟨y,hy.1,V ∩ (w \ {x}),hVo.inter (hwo.sdiff isClosed_singleton),
        ⟨hVy,hy.2⟩,fun z hz hv => hV z ⟨hz,hv.2⟩ hv.1⟩
    · refine ⟨x,hx,w,hwo,hwx,?_⟩
      intro y hy hw
      by_contra hn
      exact h ⟨y,hy,hw,hn⟩
end

#print axioms slope_ne
#print axioms affine_finite
#print axioms isolate_finite
#print axioms sparse

end ThreeCubesResearch.IX.Axis
