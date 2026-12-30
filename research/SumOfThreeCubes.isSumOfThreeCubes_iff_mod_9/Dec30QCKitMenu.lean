import Dec30QCKitGlobal

/-! A finite menu of global rows and the necessary modulus-nine condition. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

variable {n : ℤ} {r N : ℕ} {ι : Type} [Fintype ι]

def Menu (n : ℤ) (r N : ℕ) : Prop :=
  ∃ (C : ℤ) (A : Finset (ℕ → Vec)), 0 < C ∧ A.card ≤ N ∧
    (∀ T ∈ A, Row n Set.univ T) ∧
    ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → s.card ≤ r → ∃ T ∈ A, Sharp C (↑s) T

theorem gather (hn : GoodTarget n) (S : ι → Set ℕ) (size : Fintype.card ι ≤ N)
    (rows : ∀ i, ∃ (B : ℤ) (T : ℕ → Vec), 0 < B ∧ Row n (S i) T ∧ Sharp B (S i) T)
    (covers : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → s.card ≤ r → ∃ i, ↑s ⊆ S i) :
    Menu n r N := by
  classical
  choose B T hp hT sharp using rows
  choose U row keep using fun i => (hT i).complete hn
  let C := 1+∑ i, B i
  have nn (i : ι) (_ : i ∈ Finset.univ) := (hp i).le
  have m : ∀ i, B i ≤ C := by
    intro i
    have h := Finset.single_le_sum nn (Finset.mem_univ i)
    unfold C
    omega
  have p : 0 < C := by
    unfold C
    exact add_pos_of_pos_of_nonneg (by decide) (Finset.sum_nonneg nn)
  refine ⟨C,Finset.univ.image U,p,Finset.card_image_le.trans ?_,?_,?_⟩
  · simpa using size
  · intro V h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact row i
  intro s hs l
  obtain ⟨i,e⟩ := covers s hs l
  refine ⟨U i,Finset.mem_image_of_mem U (Finset.mem_univ i),?_⟩
  intro q hq
  have d := hq.mono e
  rw [keep i q d]
  exact (sharp i q d).mono (m i)

theorem Row.gcd {T : ℕ → Vec} (h : Row n Set.univ T)
    {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (i) :
    (Nat.gcd q m:ℤ) ∣ T q i - T m i := by
  have a := h.2 _ _ ⟨hq,fun _ _ => trivial⟩ (Nat.gcd_dvd_left q m) i
  have b := h.2 _ _ ⟨hm,fun _ _ => trivial⟩ (Nat.gcd_dvd_right q m) i
  exact (b.symm.trans a).dvd

theorem Menu.mod9 (h : Menu n r N) : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) := by
  obtain ⟨_,_,_,_,rows,cover⟩ := h
  obtain ⟨T,m,_⟩ := cover ∅ (by simp) (by simp)
  have hit : ((9:ℕ):ℤ) ∣ cube (T 3)-n := (rows T m).1 3 ⟨by decide,fun _ _ => trivial⟩
  have e : (n:ZMod 9) = (cube (T 3):ZMod 9) :=
    (ZMod.intCast_eq_intCast_iff ..).mpr (Int.modEq_iff_dvd.mpr hit)
  have a : ∀ x y z : ZMod 9, x^3+y^3+z^3 ≠ 4 ∧ x^3+y^3+z^3 ≠ 5 := by decide
  have f : (n:ZMod 9) ≠ 4 ∧ (n:ZMod 9) ≠ 5 := by
    rw [e]
    simpa [cube] using a (T 3 0) (T 3 1) (T 3 2)
  rintro (g|g)
  · apply f.1
    simpa using (ZMod.intCast_eq_intCast_iff n 4 9).mpr g
  apply f.2
  simpa using (ZMod.intCast_eq_intCast_iff n 5 9).mpr g

#print axioms gather
#print axioms Menu.mod9

end Kit

end ThreeCubesResearch.QC
