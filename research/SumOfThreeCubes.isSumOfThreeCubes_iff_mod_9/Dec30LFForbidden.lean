import Dec30LFMark

/-! A critical row is equivalent to avoiding a list specified by dual polynomial congruences. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

variable {V U : Vec} {L D B : ℕ}


open SumOfThreeCubes

def Avoids (n : ℤ) : Prop :=
  ∃ C : ℤ, 0 < C ∧ ∀ L : ℕ, 0 < L → ∃ X : Vec,
    (L:ℤ)^2 ∣ cube X-n ∧ Clear n C L X

theorem clear_iff (l : 0 < L) (f : (L:ℤ)^2 ∣ cube X-n) :
    Clear n C L X ↔ Probe n C L X := by
  constructor
  · intro h q d B t V v a s
    have u := Nat.pos_of_dvd_of_pos d l
    have k := Nat.pos_of_dvd_of_pos t u
    obtain ⟨z,e,r,_⟩ := representative u k (dot V X)
    refine ⟨z,e,?_⟩
    by_contra! g
    have b := (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr (t.trans d)) 2).trans f
    have m : (B:ℤ)^2 ∣ dot V X-z := by
      rw [sq]
      exact (mul_dvd_mul (Int.natCast_dvd_natCast.mpr t) (dvd_refl (B:ℤ))).trans e
    exact h q B V z ⟨d,t,v,s,r,g,a.discriminant b m⟩ ((cut_iff e).mpr a)
  intro h q B V z k a
  obtain ⟨y,e,b⟩ := h q k.top B k.sub V k.prim ((cut_iff a.1).mp a) k.small
  exact k.far.not_ge ((pow_le_pow_left₀ (abs_nonneg _) (least a.1 k.centered e) 3).trans b)

theorem avoids_iff : Avoids n ↔ Critical n := by
  rw [←pencil_iff]
  unfold Avoids Pencil
  exact exists_congr fun _ => and_congr_right fun _ =>
    forall_congr' fun _ => forall_congr' fun p =>
      exists_congr fun _ => and_congr_right fun f => clear_iff p f

theorem avoids_criterion (d : ∀ n : ℤ, DensityClaim n) :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → Avoids n := by
  rw [planes_criterion d]
  exact forall_congr' fun _ => imp_congr_right fun _ => planes_iff.trans avoids_iff.symm

#print axioms clear_iff
#print axioms avoids_iff
#print axioms avoids_criterion

end
end ThreeCubesResearch.LF
