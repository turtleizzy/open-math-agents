import Dec28XSTriRigid
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! The eventual exactness theorem gives a finite stopping condition at
every prescribed starting depth and unbounded surplus schedule. -/
namespace ThreeCubesResearch.XS.Tri

open Filter Finset

local notation "𝓤" => Ultrafilter.toFilter (hyperfilter ℕ)

theorem compact_int {f : ℕ → ℤ} {b : ℤ} (h : ∀ L, |f L|≤b) :
    ∃ a : ℤ, ∀ᶠ L : ℕ in 𝓤, a=f L := by
  let I := Icc (-b) b
  have p : ∀ᶠ L : ℕ in 𝓤, ∃ a∈(I:Set ℤ), a=f L :=
    Eventually.of_forall (fun L => ⟨_,mem_Icc.mpr (abs_le.mp (h L)),rfl⟩)
  obtain ⟨a,_,e⟩ := (Ultrafilter.eventually_exists_mem_iff I.finite_toSet).mp p
  exact ⟨a,e⟩

theorem compact (x : ℕ → Ternary) :
    ∃ u : Ternary, ∀ j, ∀ᶠ L : ℕ in 𝓤, u.val j=(x L).val j := by
  have one (j : ℕ) : ∃ a : ℤ, ∀ᶠ L : ℕ in 𝓤, a=(x L).val j :=
    compact_int (b:=(3:ℤ)^j) (fun L => by
      have := (x L).centered j
      have := abs_nonneg ((x L).val j)
      omega)
  have two (j : ℕ) : ∃ a : ℤ, ∀ᶠ L : ℕ in 𝓤, a=(x L).step j :=
    compact_int (b:=1) (fun L => (x L).short j)
  choose u hu using one
  choose v hv using two
  refine ⟨⟨u,v,?_,?_,?_⟩,hu⟩
  · intro j
    obtain ⟨L,e⟩ := (hv j).exists
    rw [e]
    exact (x L).short j
  · intro j
    obtain ⟨L,e⟩ := (hu j).exists
    rw [e]
    exact (x L).centered j
  · intro j
    obtain ⟨L,e,f,g⟩ := ((hu j).and ((hu (j+1)).and (hv j))).exists
    rw [e,f,g]
    exact (x L).next j

theorem finite_forced (n : ℤ) {r : ℕ → ℕ} (grow : ∀ m, ∃ M, ∀ j≥M, m≤r j)
    (J : ℕ) :
    ∃ L≥J, ∀ x y z : Ternary,
      (∀ j, J≤j → j≤L → (3:ℤ)^(j+r j)∣x.val j^3+y.val j^3+z.val j^3-n) →
      ∃ j, J≤j ∧ j≤L ∧ x.val j^3+y.val j^3+z.val j^3=n := by
  by_contra! h
  choose x y z hx using fun L : ℕ => h (max J L) (le_max_left _ _)
  obtain ⟨u,hu⟩ := compact x
  obtain ⟨v,hv⟩ := compact y
  obtain ⟨w,hw⟩ := compact z
  have bad (j : ℕ) (hj : J≤j) :
      (3:ℤ)^(j+r j)∣u.val j^3+v.val j^3+w.val j^3-n ∧ u.val j^3+v.val j^3+w.val j^3≠n := by
    obtain ⟨L,e,f,g,l⟩ := ((hu j).and ((hv j).and ((hw j).and
      ((eventually_ge_atTop j).filter_mono Nat.hyperfilter_le_atTop)))).exists
    have le : j≤max J L := l.trans (le_max_right _ _)
    rw [e,f,g]
    exact ⟨(hx L).1 j hj le,(hx L).2 j hj le⟩
  have acc : Accurate u v w n := by
    intro m
    obtain ⟨M,hM⟩ := grow m
    refine ⟨max J M,?_⟩
    intro j hj
    obtain ⟨a,b⟩ := max_le_iff.mp hj
    exact (pow_dvd_pow _ (Nat.add_le_add_left (hM j b) _)).trans (bad j a).1
  obtain ⟨M,t⟩ := eventual_exact acc
  exact (bad (max J M) (le_max_left _ _)).2 (t _ (le_max_right _ _))

#print axioms finite_forced
end ThreeCubesResearch.XS.Tri
