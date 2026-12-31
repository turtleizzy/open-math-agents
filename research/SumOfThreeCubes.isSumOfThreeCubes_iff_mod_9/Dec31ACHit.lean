import Dec31ACBox
import Dec30LGJoin

/-! A uniform height test gives equality of a whole linear observable on a base and each of its children. -/
namespace ThreeCubesResearch.AC

set_option maxHeartbeats 850000
noncomputable section

open Stride XS FR MeshSharp

variable {m k l s : ℕ} {n a b c d t u v x y z R D H : ℤ} {i j : Fin 3}
  {A B C X Y Z V W N : Vec}
  {P Q : Vec → ℤ → Prop}

open FX.Mesh
variable {p q r h b₀ : ℕ} {U : Vec}

/-- Only the square of the base q is required, even for a child. -/
structure Hit (n : ℤ) (q : ℕ) (Z : Vec) : Prop where
  precise : (q:ℤ)^2 ∣ cube Z-n
  height : 46656*|n| *sz Z^3 < (q:ℤ)^4

theorem Hit.legal (f : Hit n q Z) : (q:ℤ) ∣ cube Z-n :=
  (dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans f.precise

theorem Hit.short (f : Hit n q Z) (w : sz W^3 ≤ 8*(|n| *(q:ℤ)^2)) :
    18*sz W*sz Z < (q:ℤ)^2 := by
  have l := sz_nonneg W
  have a := sz_nonneg Z
  apply (pow_lt_pow_iff_left₀ (by positivity) (sq_nonneg _) (by decide : 3 ≠ (0:ℕ))).mp
  have hq : 0 < (q:ℤ)^2 := by
    have v : 0 < (q:ℤ)^4 := lt_of_le_of_lt (by positivity) f.height
    exact sq_pos_of_ne_zero (fun e => by rw [e] at v;norm_num at v)
  rw [mul_pow,mul_pow]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left w (by decide : (0:ℤ) ≤ 18^3)) (by positivity : 0 ≤ sz Z^3))
  linarith only [mul_lt_mul_of_pos_right f.height hq]

theorem Hit.equal (x : Hit n q X) (y : Hit n q Y)
    (c : ∀ i, (q:ℤ) ∣ Y i-X i) (p : Seven.parallel q W X)
    (w : sz W^3 ≤ 8*(|n| *(q:ℤ)^2)) : dot W X=dot W Y :=
  LG.fit (Seven.dot_diff p c x.precise y.precise) (x.short w) (y.short w)

theorem height_budget (z : (8*|n|)^4 ≤ (q:ℤ))
    (w : sz W^3 ≤ 8*(|n| *(q:ℤ)^2)) : sz W^4 ≤ (q:ℤ)^3 := by
  have a := sz_nonneg W
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ (0:ℕ))).mp
  rw [←pow_mul,show (4:ℕ)*3=3*4 from rfl,pow_mul]
  apply (pow_le_pow_left₀ (by positivity) w 4).trans
  rw [←mul_assoc,mul_pow]
  apply (mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ ((q:ℤ)^2)^4)).trans
  exact le_of_eq (by ring)

#print axioms Hit.equal
#print axioms height_budget

end
end ThreeCubesResearch.AC
