import Dec30LFAddress

/-! Small projective phases at one modulus imply all the scalar carry tests there. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

variable {V U : Vec} {L D B : ℕ}


omit [NeZero q] in
theorem room (p : 0 < C) (u : 0 < q) (t : 0 < r)
    (k : 48^3*C*r^3 ≤ (q:ℤ)^2) (w : sz V ≤ 2*r)
    (f : sz Y ≤ q) (h : |z|^3 ≤ C*sz V^3*(q:ℤ)^4) :
    4*(|z| +|dot V Y|) ≤ (q:ℤ)^2 := by
  have pq : (1:ℤ) ≤ q := by exact_mod_cast u
  have g : 48*r ≤ q := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (Int.natCast_nonneg q)
    refine le_trans ?_ (k.trans (pow_le_pow_right₀ pq (by decide)))
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ C by omega)
      (show 0 ≤ 48^3*r^3 by positivity)]
  have m : 8*|z| ≤ (q:ℤ)^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity : 0 ≤ (q:ℤ)^2)
    have j := pow_le_pow_left₀ (sz_nonneg V) w 3
    have e := h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left j p.le) (show 0 ≤ (q:ℤ)^4 by positivity))
    rw [mul_pow]
    linarith only [e,mul_le_mul_of_nonneg_right k (show 0 ≤ (q:ℤ)^4 by positivity),
      show 0 ≤ C*r^3*(q:ℤ)^4 by positivity]
  have y := (Seven.dot_le V Y).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left w (by decide : (0:ℤ) ≤ 3))
    f (sz_nonneg Y) (by positivity))
  linarith only [m,y,mul_le_mul_of_nonneg_right g (Int.natCast_nonneg q)]

theorem checks_of_faces (h : Faces n C L X) (p : 0 < C)
    (f : (q:ℤ)^2 ∣ cube X-n) (d : q ∣ L) :
    Test n (48^3*C) q (red q X) := by
  have pq := NeZero.pos q
  choose W w using red_mod q X
  have l : red q X+(q:ℤ) • W = X := by
    ext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,←w i]
    ring
  have s : (q:ℤ) ∣ n-cube (red q X) := by
    apply red_level
    rw [←neg_sub]
    exact dvd_neg.mpr ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans f)
  intro r t k a v
  let V : Vec := fun i => ((a • linear q (red q X)) i).valMinAbs
  have u : sz V ≤ 2*r := bound v
  have b (i) : (V i:ZMod q) = (a • linear q (red q X)) i := by simp [V]
  have x := touch_of_scale (V:=V) (a:=a) f (by rw [linear_down (red_mod q X)];exact b)
  obtain ⟨z,z₁,z₂⟩ := h q d V x
  have y := room p pq t k u (red_small pq X) z₂
  have o := phase_small f l s b z₁
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < q by exact_mod_cast pq)
  linarith only [y,o]

#print axioms room
#print axioms checks_of_faces

end
end ThreeCubesResearch.LF
