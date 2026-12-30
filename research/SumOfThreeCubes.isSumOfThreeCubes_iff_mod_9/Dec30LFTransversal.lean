import Dec30LFPencil

/-! Every nonzero integer direction has a short integral vector perpendicular to it. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

variable {V U : Vec} {L D B : ℕ}


theorem transversal (nz : V ≠ 0) :
    ∃ W : Vec, W ≠ 0 ∧ dot V W=0 ∧ sz W^2 ≤ 24*sz V := by
  have p := sz_pos nz
  let m := (6*sz V).toNat
  let k := m.sqrt+1
  have u : (m:ℤ) = 6*sz V := Int.toNat_of_nonneg (by positivity)
  have b : (k:ℤ)^2 ≤ 24*sz V := by
    have l : (m.sqrt:ℤ)^2 ≤ m := by exact_mod_cast Nat.sqrt_le' m
    have e : (1:ℤ) ≤ m.sqrt := by
      exact_mod_cast (Nat.sqrt_pos.mpr (show 1 ≤ m by omega))
    unfold k
    push_cast
    nlinarith
  have c : (m:ℤ) < (k:ℤ)^2 := by
    exact_mod_cast (by rw [sq];exact Nat.lt_succ_sqrt m : m < k^2)
  let S : Finset Vec := Fintype.piFinset fun _ => Icc (0:ℤ) k
  let D := 3*sz V*(k:ℤ)
  let I := Icc (-D) D
  have g : 0 ≤ D := by unfold D; positivity
  have a : I.card < S.card := by
    apply Int.ofNat_lt.mp
    unfold I S
    rw [Fintype.card_piFinset_const,Int.card_Icc_of_le _ _ (by omega),Nat.cast_pow,
      Int.card_Icc_of_le _ _ (by omega)]
    unfold D
    have w := mul_lt_mul_of_pos_right c (by unfold k;positivity : 0 < (k:ℤ))
    rw [u] at w
    nlinarith only [w,Int.natCast_nonneg k,sq_nonneg (k:ℤ)]
  have l : Set.MapsTo (dot V) (S : Set Vec) I := by
    intro X h
    have y : sz X ≤ k := by
      apply FX.Mesh.bound
      intro i
      have e := mem_Icc.mp (Fintype.mem_piFinset.mp h i)
      exact (abs_of_nonneg e.1).le.trans e.2
    exact mem_Icc.mpr (abs_le.mp ((Seven.dot_le V X).trans
      (mul_le_mul_of_nonneg_left y (by positivity))))
  obtain ⟨X,x,Y,y,d,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to a l
  have o : sz (X-Y) ≤ k := by
    apply FX.Mesh.bound
    intro i
    have f := mem_Icc.mp (Fintype.mem_piFinset.mp x i)
    have z := mem_Icc.mp (Fintype.mem_piFinset.mp y i)
    rw [Pi.sub_apply,abs_le]
    constructor <;> omega
  refine ⟨X-Y,sub_ne_zero.mpr d,?_,(pow_le_pow_left₀ (sz_nonneg _) o 2).trans b⟩
  simp only [dot,Pi.sub_apply] at e ⊢
  linear_combination e

#print axioms transversal

end
end ThreeCubesResearch.LF
