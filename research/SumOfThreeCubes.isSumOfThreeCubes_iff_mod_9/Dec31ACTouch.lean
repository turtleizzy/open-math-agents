import Dec31ACCenter
import Dec29SevenResonance

/-! A single lift at the large product forces exact contact with the recovered rational center. -/
namespace ThreeCubesResearch.AC

set_option maxHeartbeats 850000
noncomputable section

open Stride XS FR MeshSharp

variable {m k l s : ℕ} {n a b c d t u v x y z R D H : ℤ} {i j : Fin 3}
  {A B C X Y Z V W N : Vec}
  {P Q : Vec → ℤ → Prop}

open FX.Mesh
variable {p q r h b₀ : ℕ} {U : Vec}

structure Bridge (R n : ℤ) (s : ℕ) (X Y : Vec) : Prop where
  agree : ∀ i, (s:ℤ) ∣ Y i - X i
  level : (s:ℤ)^2 ∣ cube Y-n
  size : 9*R^900*(1+sz Y) < (s:ℤ)^2

theorem Bnd.norm (u : Bnd R k A) : sz A ≤ R^k := bound u

theorem Bridge.close (b : Bridge R n s X Y) (z : Center R n s X A D) :
    ∀ i, (s:ℤ) ∣ D*Y i - A i := by
  intro i
  convert dvd_sub (dvd_mul_of_dvd_right (b.agree i) D) (z.close i) using 1 <;> try rfl
  ring

theorem Bridge.taylor (b : Bridge R n s X Y) (z : Center R n s X A D) :
    (s:ℤ)^2 ∣ 3*polar (A - D • Y) A := by
  have a : (s:ℤ)^2 ∣ cube A-n*D^3 := by rw [z.eqn,sub_self];exact dvd_zero _
  have t : (s:ℤ)^2 ∣ cube (D • Y)-n*D^3 := by
    rw [Stride.cube_scale,mul_comm n,←mul_sub]
    exact dvd_mul_of_dvd_right b.level _
  have w : Seven.parallel s (MeshContact.Square A) A :=
    ⟨1,fun i => by simp [MeshContact.Square]⟩
  have f : ∀ i, (s:ℤ) ∣ (D • Y) i - A i := b.close z
  convert Seven.dot_diff w f a t using 1
  simp only [polar,dot,MeshContact.Square,Pi.sub_apply]
  ring

theorem Bridge.touch (b : Bridge R n s X Y) (z : Center R n s X A D) :
    polar (A - D • Y) A = 0 := by
  have r : 0 ≤ R^300 := (sz_nonneg A).trans z.nums.norm
  have u : sz (A - D • Y) ≤ R^300*(1+sz Y) := by
    apply (sub_sz _ _).trans
    rw [sc_sz,mul_add,mul_one]
    exact add_le_add z.nums.norm (mul_le_mul_of_nonneg_right z.den (sz_nonneg Y))
  have a : sz (MeshContact.Square A) ≤ (R^300)^2 :=
    bound (fun i => by
      rw [MeshContact.Square,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (z.nums i) 2)
  have g : |polar (A - D • Y) A| ≤ 3 * (R^300*(1+sz Y)) * (R^300)^2 := by
    apply (Seven.dot_le _ (MeshContact.Square A)).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left u (by decide)) a
      (sz_nonneg _) (by have := sz_nonneg Y;positivity)
  have l : |3*polar (A - D • Y) A| < (s:ℤ)^2 := by
    rw [abs_mul,abs_of_pos (by decide : (0:ℤ) < 3)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left g (by decide))
    rw [show 3*(3*(R^300*(1+sz Y))*(R^300)^2) = 9*R^900*(1+sz Y) by ring]
    exact b.size
  exact (mul_eq_zero.mp (zero_of_small_dvd (b.taylor z) l)).resolve_left (by decide)

#print axioms Bridge.touch

end
end ThreeCubesResearch.AC
