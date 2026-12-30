import Dec30LFPrimitive

/-! A bounded test on primitive directions, including the loss from dividing out their common factors. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

variable {V U : Vec} {L D B : ℕ}


def Probe (n C : ℤ) (L : ℕ) (X : Vec) : Prop :=
  ∀ q : ℕ, q ∣ L → ∀ B : ℕ, B ∣ q → ∀ V : Vec, Prim V → Touch n B X V →
    C*sz V^3*q < (B:ℤ)^3 → Close C q B X V

def Pencil (n : ℤ) : Prop :=
  ∃ C : ℤ, 0 < C ∧ ∀ L : ℕ, 0 < L → ∃ X : Vec,
    (L:ℤ)^2 ∣ cube X-n ∧ Probe n C L X

omit [NeZero q] in
theorem cheap (p : 0 < q) (b : 0 < B) (h : (B:ℤ)^3 ≤ C*sz V^3*q) (X : Vec) :
    Close C q B X V := by
  let m := (q:ℤ)*B
  have g : 0 < m := by unfold m; positivity
  refine ⟨dot V X % m,?_,?_⟩
  · change m ∣ _
    rw [Int.dvd_iff_emod_eq_zero,←Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.emod_emod]
  have f : |dot V X % m| ≤ m := (abs_of_nonneg (Int.emod_nonneg _ g.ne')).le.trans
    (Int.emod_lt_of_pos _ g).le
  apply (pow_le_pow_left₀ (abs_nonneg _) f 3).trans
  unfold m
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (q:ℤ)^3)]

theorem probe_iff (p : 0 < L) : Probe n C L X ↔ Faces n C L X := by
  constructor
  · intro h q e V t
    have u := Nat.pos_of_dvd_of_pos e p
    apply divide_all (B:=q) _ dvd_rfl t
    intro B d W k w
    rcases lt_or_ge (C*sz W^3*q) ((B:ℤ)^3) with r|r
    · exact h q e B d W k w r
    exact cheap u (Nat.pos_of_dvd_of_pos d u) r X
  intro h q e B d V _ t _
  exact h.all e (Nat.pos_of_dvd_of_pos e p) d t

theorem pencil_iff : Pencil n ↔ Critical n := by
  rw [←planes_iff]
  unfold Pencil Planes
  exact exists_congr fun _ => and_congr_right fun _ =>
    forall_congr' fun _ => forall_congr' fun p =>
      exists_congr fun _ => and_congr_right fun _ => probe_iff p

#print axioms probe_iff
#print axioms pencil_iff

end
end ThreeCubesResearch.LF
