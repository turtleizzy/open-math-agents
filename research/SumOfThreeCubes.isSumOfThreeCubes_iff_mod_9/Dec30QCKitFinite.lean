import Dec30QCKitMenu

/-! An unconditional finite selection at the critical exponent for any fixed support cardinal. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

variable {n : ℤ}

theorem branches (hn : GoodTarget n) (c : ℤ) (k : ℕ) :
    ∃ F : Fin k → Branch n c,
      Pairwise (fun i j => (F i).delta.natAbs.Coprime (F j).delta.natAbs) := by
  let P (_ : Fin k) (d : ℕ) : Prop := ∃ b : Branch n c, d=b.delta.natAbs
  have choose (i : Fin k) (M : ℕ) (hm : 0 < M) :
      ∃ d, 0 < d ∧ M.Coprime d ∧ P i d := by
    obtain ⟨b,ne,h⟩ := choose_branch hn c M hm
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] at h
    exact ⟨b.delta.natAbs,Int.natAbs_pos.mpr ne,h,b,rfl⟩
  obtain ⟨d,hd,cp⟩ := pack P choose
  unfold P at hd
  choose F e using hd
  refine ⟨F,fun i j ne => ?_⟩
  dsimp only
  rw [←e,←e]
  exact cp ne

def count (r : ℕ) := ((3^(r+1)-1)/2)*(r+1)

theorem finite (hn : GoodTarget n) (r : ℕ) : Menu n r (count r) := by
  obtain ⟨b,_⟩ := get_base (r+1) 1
  choose F cp using fun d : Ray (r+1) => branches hn (b.rad d) (r+1)
  let S (i : Ray (r+1) × Fin (r+1)) := (F i.1 i.2).safe
  apply gather hn S
  · rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (ray_card _)
  · exact fun i => (F i.1 i.2).row (b.no_cube i.1)
  intro s hs l
  obtain ⟨d,h⟩ := b.tests.cover s hs (by omega)
  obtain ⟨j,g⟩ := avoid (fun i => (F d i).delta.natAbs) (cp d) s hs
    (by rw [Fintype.card_fin];omega)
  exact ⟨(d,j),fun p m => ⟨h m,(prime_cop (hs p m)).mpr (g p m)⟩⟩

theorem finite_iff (nz : n ≠ 0) (r : ℕ) :
    Menu n r (count r) ↔ ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) :=
  ⟨Menu.mod9,fun h => finite ⟨nz,h⟩ r⟩

#print axioms finite
#print axioms finite_iff

end Kit

end ThreeCubesResearch.QC
