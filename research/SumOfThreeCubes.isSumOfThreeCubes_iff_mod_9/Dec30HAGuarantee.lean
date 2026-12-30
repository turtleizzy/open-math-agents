import Dec30HASelect
import Dec30QCDrawIff

/-! One countable sequence works at all exponents and on all finitely generated multiplicative submonoids. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

structure Guarantee (n : ℤ) (R : ℕ → ℕ → Vec) : Prop where
  row : ∀ i, Row n (R i)
  hit : ∀ I : Finset ℕ, ∃ C : ℤ, 0 < C ∧ ∀ (S P : Finset ℕ) (m r k : ℕ),
    (∀ q ∈ S,0 < q) → (∀ p ∈ P,p.Prime) → m ≤ r*(k+1) → S.card*k+P.card < I.card →
    ∃ i ∈ I, (∀ b, Over P b → sz (R i b) ≤ C*b) ∧
      ∀ q ∈ Submonoid.closure (S : Set ℕ), ∀ b, Over P b → Short C (R i) m r (q*b)

theorem valid (v : Row n T) : ¬ (n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  apply QC.Draw.row_mod9 (V:=T)
  exact ⟨fun q p => v.precise q p.1,fun q r p e i => Int.modEq_iff_dvd.mpr
    (v.compatible q r (Nat.pos_of_dvd_of_pos e p.1) p.1 e i)⟩

theorem zero : Guarantee 0 (fun _ _ => 0) := by
  refine ⟨fun _ => ⟨fun _ _ _ _ _ _ => by simp,fun _ _ => by simp [cube]⟩,?_⟩
  intro I
  refine ⟨1,by decide,?_⟩
  intro S P m r k h p t l
  obtain ⟨i,u⟩ := card_pos.mp (show 0 < I.card by omega)
  refine ⟨i,u,fun b _ => by simp [sz],?_⟩
  intro q y b z
  have o : 0 < q := (fits_closure (D:=1) (m:=1) (r:=1)
    (fun a j => fits_of_coprime (by simp) (h a j) 1 1) y).1
  have g : 1 ≤ ((↑(q*b:ℕ)):ℤ) := by exact_mod_cast Nat.mul_pos o z.1
  have e : sz (0:Vec) ≤ (1:ℤ) := by simp [sz]
  exact (pow_le_pow_left₀ (sz_nonneg _) e (2*m)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ g))

theorem guaranteed {R : ℕ → ℕ → Vec} (v : Guarantee n R) :
    ¬ (n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := valid (v.row 0)

theorem build (ok : ¬ (n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    ∃ R, Guarantee n R := by
  by_cases e : n = 0
  · subst n; exact ⟨_,zero⟩
  obtain ⟨f,h,_⟩ := series e ok 1 Nat.one_pos
  refine ⟨fun i => (f i).points,fun i => (f i).row,?_⟩
  intro I
  exact ⟨cap f I,cap_pos f I,fun _ _ _ _ _ a b c d => h.hit a b c d⟩

theorem guarantee_iff (n : ℤ) :
    (∃ R, Guarantee n R) ↔ ¬ (n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) :=
  ⟨fun ⟨_,v⟩ => guaranteed v,build⟩

#print axioms build
#print axioms guarantee_iff

end
end ThreeCubesResearch.HA
