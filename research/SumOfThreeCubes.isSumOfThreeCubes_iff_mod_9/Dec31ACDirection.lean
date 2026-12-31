import Dec31ACFan

/-! A bounded scalar suffices to recover the derivative against any common tangent direction. -/
namespace ThreeCubesResearch.AC

set_option maxHeartbeats 850000
noncomputable section

open Stride XS FR MeshSharp

variable {m k l s : ℕ} {n a b c d t u v x y z R D H : ℤ} {i j : Fin 3}
  {A B C X Y Z V W N : Vec}
  {P Q : Vec → ℤ → Prop}

open FX.Mesh
variable {p q r h b₀ : ℕ} {U : Vec}

open Finset
open scoped Classical

variable {I : Finset ℕ} {L : ℕ}
  {T F : ℕ → Vec} {a₀ : ℕ → ℤ}

theorem parallel_change (w : Seven.parallel q W Z) (g : ∀ i, (q:ℤ) ∣ Z i-X i) :
    Seven.parallel q W X := by
  obtain ⟨c,h⟩ := w
  refine ⟨c,fun i => ?_⟩
  rw [show W i - c*X i^2 = W i - c*Z i^2 + (Z i-X i)*(c*(Z i+X i)) by ring]
  exact dvd_add (h i) (dvd_mul_of_dvd_left (g i) _)

theorem annihilate (a : dot V W = 0) (b : Seven.parallel q W X) (j : Fin 3) :
    (q:ℤ) ∣ W j * polar V X := by
  obtain ⟨c,f⟩ := b
  have t := dvd_add (dvd_add (dvd_mul_of_dvd_left (f 0) (V 0))
    (dvd_mul_of_dvd_left (f 1) (V 1))) (dvd_mul_of_dvd_left (f 2) (V 2))
  have g : (q:ℤ) ∣ c*polar V X := by
    convert dvd_neg.mpr t using 1 <;> try rfl
    unfold dot at a
    unfold polar
    linear_combination a
  convert dvd_add (dvd_mul_of_dvd_left (f j) (polar V X))
    (dvd_mul_of_dvd_left g (X j^2)) using 1 <;> try rfl
  ring

theorem Note.le (w : Note s X q Z W a) : sz W ≤ (q:ℤ) := by
  apply (pow_le_pow_iff_left₀ (sz_nonneg _) (Int.natCast_nonneg q) (by decide : 4 ≠ (0:ℕ))).mp
  have g : (1:ℤ) ≤ q := by
    by_contra! t
    have e : (q:ℤ)=0 := by omega
    have v := w.size
    rw [e] at v
    norm_num at v
    exact v.not_gt (pow_pos (sz_pos w.nz) _)
  exact w.size.trans (pow_le_pow_right₀ g (by decide))

theorem Note.direction (w : Note s X q Z W a) (c : ∀ i, (q:ℤ) ∣ Z i-X i)
    (d : dot V W = 0) : q ∣ (sz W).toNat*(polar V X).natAbs := by
  obtain ⟨i,t⟩ := max_coord W
  have u := Int.natCast_dvd.mp (annihilate d (parallel_change w.dir c) i)
  rw [← t,←Int.natCast_natAbs,Int.toNat_natCast]
  simpa only [Int.natAbs_mul] using u

#print axioms Note.direction

end
end ThreeCubesResearch.AC
