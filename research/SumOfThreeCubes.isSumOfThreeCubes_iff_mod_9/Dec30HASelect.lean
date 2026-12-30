import Dec30HAHeight

/-! Simultaneous selection with a separate allowance for unrestricted powers of primes. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

variable {f : ℕ → Anchor n} {S I : Finset ℕ}

variable {P : Finset ℕ}

theorem DisjointPoles.discard (h : DisjointPoles f) (I P : Finset ℕ)
    (p : ∀ a ∈ P, a.Prime) :
    ∃ F ⊆ I, F.card ≤ P.card ∧ ∀ i ∈ I, i ∉ F → ∀ a ∈ P, ¬ a ∣ (f i).D.natAbs := by
  let J (a : ℕ) := I.filter fun i => a ∣ (f i).D.natAbs
  have l (a) (u : a ∈ P) : (J a).card ≤ 1 := by
    apply card_le_one.mpr
    intro i b j c
    by_contra ne
    have v := Nat.Coprime.of_dvd_left (mem_filter.mp b).2 (h ne)
    exact (p a u).coprime_iff_not_dvd.mp v (mem_filter.mp c).2
  refine ⟨P.biUnion J,?_,?_,?_⟩
  · intro i u
    obtain ⟨_,_,v⟩ := mem_biUnion.mp u
    exact (mem_filter.mp v).1
  · exact card_biUnion_le.trans ((sum_le_sum l).trans (by simp))
  intro i b c a d e
  exact c (mem_biUnion.mpr ⟨a,d,mem_filter.mpr ⟨b,e⟩⟩)

def Over (P : Finset ℕ) (b : ℕ) :=
  0 < b ∧ ∀ p : ℕ, p.Prime → p ∣ b → p ∈ P

theorem DisjointPoles.select (h : DisjointPoles f) (pos : ∀ q ∈ S, 0 < q)
    (p : ∀ a ∈ P, a.Prime) (t : m ≤ r*(k+1)) (l : S.card*k+P.card < I.card) :
    ∃ i ∈ I, (∀ q ∈ S,Fits (f i).D m r q) ∧ ∀ b, Over P b → (f i).D.natAbs.Coprime b := by
  obtain ⟨B,_,u,y⟩ := h.exceptional pos I t
  obtain ⟨F,_,v,z⟩ := h.discard I P p
  have c := (card_union_le B F).trans_lt ((Nat.add_le_add u v).trans_lt l)
  obtain ⟨i,s,d⟩ := exists_mem_notMem_of_card_lt_card c
  refine ⟨i,s,y i s (fun a => d (mem_union_left _ a)),?_⟩
  intro b a
  exact Nat.coprime_of_dvd (fun x hx dx db =>
    z i s (fun k => d (mem_union_right _ k)) x (a.2 x hx db) dx)

theorem DisjointPoles.hit (h : DisjointPoles f) (pos : ∀ q ∈ S, 0 < q)
    (p : ∀ a ∈ P, a.Prime) (t : m ≤ r*(k+1)) (l : S.card*k+P.card < I.card) :
    ∃ i ∈ I, (∀ b, Over P b → sz ((f i).points b) ≤ cap f I*b) ∧
      ∀ q ∈ Submonoid.closure (S : Set ℕ), ∀ b, Over P b → Short (cap f I) (f i).points m r (q*b) := by
  obtain ⟨i,s,v,y⟩ := h.select pos p t l
  have e := le_cap f i s
  exact ⟨i,s,fun b u => (f i).linear e u.1 (y b u),
    fun _ j b u => (f i).large_set e v j u.1 (y b u)⟩

#print axioms DisjointPoles.select
#print axioms DisjointPoles.hit

end
end ThreeCubesResearch.HA
