import Dec30RNLight

/-! Choose the least attainable level without altering any residue class. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}


variable {Ω : Type} [Fintype Ω] {C : ℕ → ℝ}

def Tail (b : Ω → ℕ) : Prop :=
  ∀ d : ℕ, 4^d*(univ.filter (fun x => d < b x)).card ≤ Fintype.card Ω

theorem assign (E : Ω → ℕ → Prop)
    (u : ∀ d : ℕ, 4^d*(univ.filter fun x => ¬ E x d).card ≤ Fintype.card Ω) :
    ∃ b : Ω → ℕ, (∀ x, E x (b x)) ∧ Tail b := by
  have e (x) : ∃ d, E x d := by
    let n := Fintype.card Ω
    refine ⟨n,?_⟩
    by_contra c
    have a := card_pos.mpr (show (univ.filter fun y => ¬ E y n).Nonempty from
      ⟨x,mem_filter.mpr ⟨mem_univ _,c⟩⟩)
    have h : n < 4^n := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide) _)
    exact h.not_ge ((Nat.le_mul_of_pos_right _ a).trans (u n))
  refine ⟨fun x => Nat.find (e x),fun x => Nat.find_spec (e x),fun d => ?_⟩
  apply le_trans _ (u d)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,Nat.find_min (e x) (mem_filter.mp hx).2⟩

structure PrefixLaw (m : ℤ) (C : ℕ → ℝ) (L : ℕ) (T : Ω → ℕ → Vec)
    (B : Ω → ℕ → ℕ) : Prop where
  coherent : ∀ x, Prefix m L (T x)
  good : ∀ x q, q ∣ L → Guard (C (B x q)) (2/3) q (T x q)
  tail : ∀ q, q ∣ L → Tail (fun x => B x q)

theorem assemble {X : Ω → Vec} (T : ℕ → Ω → ℕ → Vec)
    (f : ∀ d x, Prefix m L (T d x))
    (g : ∀ d x q, q ∣ L → ∀ j, T d x q j ≡ X x j [ZMOD (q:ℤ)])
    (h : ∀ d q, q ∣ L → 4^d*(univ.filter fun x =>
       ¬ Guard (C d) (2/3) q (T d x q)).card ≤ Fintype.card Ω) :
    ∃ F B, PrefixLaw (Ω:=Ω) m C L F B := by
  choose! b y t using fun q (e : q ∣ L) =>
    assign (fun x d => Guard (C d) (2/3) q (T d x q)) (fun d => h d q e)
  refine ⟨fun x q => T (b q x) x q,fun x q => b q x,
    fun x => ⟨fun q => (f _ _).small q,fun q e => (f _ _).hit q e,?_⟩,
    fun x q e => y q e x,t⟩
  intro q r d u j
  exact (g _ x q (dvd_trans u d) j).trans
    ((g _ x r d j).symm.of_dvd (Int.natCast_dvd_natCast.mpr u))

#print axioms assemble

end
end ThreeCubesResearch.RN
