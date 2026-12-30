import Dec30QCDrawLogGap

/-! Linear row count for fixed prime supports and a six-row bound below height exponent seven fifths. -/
namespace ThreeCubesResearch.QC

open Stride FX.Mesh

namespace Draw

open Finset

variable {m : ℤ} {M r : ℕ} {σ β C : ℝ} {T : Fin M → ℕ → Vec}

theorem Family.support (h : Family m M β σ C T) (p : 0 < M)
    (S : Finset ℕ) (k : (S.card:ℝ) ≤ M*σ) :
    ∃ i, ∀ q : ℕ, Kit.Over (S:Set ℕ) q → Guard C β q (T i q) := by
  by_contra! n
  choose q a b using n
  have low := gap_support (J:=univ) (q:=q) (σ:=σ) ⟨⟨0,p⟩,mem_univ _⟩
    (fun i _ => (a i).1) (fun I _ hi => h.gap I hi q fun i _ => ⟨(a i).1,b i⟩)
  have sub : univ.biUnion (fun i => (q i).primeFactors) ⊆ S := by
    intro t e
    obtain ⟨i,_,f⟩ := mem_biUnion.mp e
    exact (a i).2 t f
  rw [card_univ,Fintype.card_fin] at low
  exact low.not_ge ((Nat.cast_le.mpr (card_le_card sub)).trans k)

def Menu (m : ℤ) (M r : ℕ) (β : ℝ) :=
  ∃ (C : ℝ) (T : Fin M → ℕ → Vec), 0 < C ∧ (∀ i, Kit.Row m Set.univ (T i)) ∧
    (∀ q : ℕ, 0 < q → ∃ i, Guard C β q (T i q)) ∧
    ∀ S : Finset ℕ, S.card ≤ r →
      ∃ i, ∀ q : ℕ, Kit.Over (S:Set ℕ) q → Guard C β q (T i q)

theorem Menu.mod9 (h : Menu m M r β) : ¬(m≡4 [ZMOD 9] ∨ m≡5 [ZMOD 9]) := by
  obtain ⟨_,_,_,a,b,_⟩ := h
  obtain ⟨i,_⟩ := b 1 (by decide)
  exact row_mod9 (a i)

theorem menu_iff (nz : m ≠ 0) (p : 0 < M)
    (hb : 0 ≤ β) (hs : 0 < σ) (ht : σ+3*β < 2)
    (l : 1 ≤ (M:ℝ)*σ) (k : (r:ℝ) ≤ M*σ) :
    Menu m M r β ↔ ¬(m≡4 [ZMOD 9] ∨ m≡5 [ZMOD 9]) := by
  refine ⟨Menu.mod9,fun h => ?_⟩
  obtain ⟨C,T,f⟩ := families ⟨nz,h⟩ M hb hs ht
  exact ⟨C,T,f.pos,f.row,f.pointwise p l,
    fun S e => f.support p S ((Nat.cast_le.mpr e).trans k)⟩

theorem six (nz : m ≠ 0) (hb : 0 ≤ β) (ht : β < 11/18) :
    Menu m 6 1 β ↔ ¬(m≡4 [ZMOD 9] ∨ m≡5 [ZMOD 9]) := by
  apply menu_iff (σ:=1/6) nz (by decide) hb (by norm_num) (by linarith)
    <;> norm_num

theorem six_per_prime (nz : m ≠ 0) (hr : 0 < r) (hb : 0 ≤ β) (ht : β < 11/18) :
    Menu m (6*r) r β ↔ ¬(m≡4 [ZMOD 9] ∨ m≡5 [ZMOD 9]) := by
  apply menu_iff (σ:=1/6) nz (by positivity) hb (by norm_num) (by linarith)
    <;> push_cast <;> linarith [one hr]

theorem six_example (nz : m ≠ 0) :
    Menu m 6 1 (61/100) ↔ ¬(m≡4 [ZMOD 9] ∨ m≡5 [ZMOD 9]) :=
  six nz (by norm_num) (by norm_num)

#print axioms Family.support
#print axioms menu_iff
#print axioms six
#print axioms six_per_prime
#print axioms six_example

end Draw

end ThreeCubesResearch.QC
