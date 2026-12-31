import Dec31ACSingle

/-! All requested moduli are polynomial in the smallest cutoff. The number of challenges in any one play is bounded by the number of primes plus two. -/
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

variable {M Y₀ c₀ d₀ k₀ t₀ : ℕ}

variable {J E : Finset ℕ} {S : ℕ → Vec} {b₁ : ℕ}

def width : ℕ := 1800000
def InRange (M q : ℕ) := M ≤ q ∧ q ≤ M^width

theorem Band.one (b : Band n M Y₀ I) : 1 ≤ M := le_trans (by decide) b.start

theorem Band.reference (b : Band n M Y₀ I) : InRange M (baseProduct I) :=
  ⟨(le_self_pow₀ b.one (by decide : blocks ≠ 0)).trans b.mass.1.le,
    b.mass.2.trans (Nat.pow_le_pow_right b.one (by decide))⟩

theorem Band.opening_range (b : Band n M Y₀ I) (t : q ∈ I) (p : 0 < h) (u : h ≤ Y₀) :
    InRange M (q*h) := by
  have g := b.range q t
  refine ⟨g.1.le.trans (Nat.le_mul_of_pos_right _ p),?_⟩
  calc
    _ ≤ M^2 * M := Nat.mul_le_mul g.2 (u.trans b.stop)
    _ = M^3 := (pow_succ M 2).symm
    _ ≤ _ := Nat.pow_le_pow_right b.one (by decide)

theorem Band.challenge_range (b : Band n M Y₀ I) (sd : s ∣ baseProduct I)
    (lo : ((M:ℤ)^4)^20000 < (q:ℤ)) (hi : (q:ℤ) ≤ ((M:ℤ)^4)^20300)
    (e : h ∈ challenge s q) : InRange M h := by
  rw [←pow_mul] at lo hi
  have a : M ≤ q := (le_self_pow₀ b.one (by decide : (4:ℕ)*20000 ≠ 0)).trans
    (by exact_mod_cast lo.le)
  have z : q ≤ M^(4*20300) := by exact_mod_cast hi
  have f : s ≠ 0 := ne_zero_of_dvd_ne_zero b.free.ne_zero sd
  have g (w : ℕ) (d : w ∣ s) : InRange M (q*w) := by
    have u := Nat.le_of_dvd (Nat.pos_of_ne_zero b.free.ne_zero) (d.trans sd)
    refine ⟨a.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero
      (ne_zero_of_dvd_ne_zero f d))),?_⟩
    calc
      _ ≤ M^(4*20300)*M^(2*blocks) := Nat.mul_le_mul z (u.trans b.mass.2)
      _ = M^(4*20300+2*blocks) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right b.one (by decide)
  rcases mem_insert.mp e with rfl|e
  · exact g s (dvd_refl _)
  rcases mem_insert.mp e with rfl|e
  · simpa only [mul_one] using g 1 (one_dvd _)
  obtain ⟨p,hp,rfl⟩ := mem_image.mp e
  exact g p (Nat.mem_primeFactors.mp hp).2.1

theorem challenge_size (f : m ≠ 0) (d : s ∣ m) :
    (challenge s q).card ≤ m.primeFactors.card + 2 := by
  unfold challenge children
  have p := Finset.card_le_card (Nat.primeFactors_mono d f)
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (Finset.card_insert_le _ _).trans
  exact Nat.add_le_add_right (Finset.card_image_le.trans p) _

#print axioms Band.challenge_range
#print axioms challenge_size

end
end ThreeCubesResearch.AC
