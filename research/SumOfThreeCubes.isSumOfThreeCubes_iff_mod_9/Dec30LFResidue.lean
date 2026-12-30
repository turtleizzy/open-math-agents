import Dec30LFRadius

/-! The finite scalar test uses a single triple at the top modulus and its standard residues at divisors. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

def red (q : ℕ) (X : Vec) : Vec := fun i => X i % (q:ℤ)

def Checks (n C : ℤ) (q : ℕ) (X : Vec) : Prop :=
  ∀ e : NeZero q, @Test n C q e (red q X)

def Search (n : ℤ) : Prop :=
  ∃ C : ℤ, 0 < C ∧ ∀ L : ℕ, 0 < L → ∃ X : Vec, sz X ≤ (L:ℤ) ∧
    (L:ℤ) ∣ n-cube X ∧ ∀ q : ℕ, q ∣ L → Checks n C q X

omit [NeZero q] in
theorem red_small (p : 0 < q) (X : Vec) : sz (red q X) ≤ (q:ℤ) := by
  have h : 0 < (q:ℤ) := by exact_mod_cast p
  exact bound fun i => (abs_of_nonneg (Int.emod_nonneg (X i) h.ne')).le.trans
    (Int.emod_lt_of_pos (X i) h).le

omit [NeZero q] in
theorem red_mod (q : ℕ) (X : Vec) : FX.Mesh.congr q X (red q X) := by
  intro i
  rw [red,Int.dvd_iff_emod_eq_zero,←Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.emod_emod]

omit [NeZero q] in
theorem red_eq (h : FX.Mesh.congr q X Y) : red q X = red q Y := by
  ext i
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp (h i))

omit [NeZero q] in
theorem red_down (d : q ∣ Q) (X : Vec) :
    red q (red Q X) = red q X := by
  ext i
  exact Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.mpr d)

omit [NeZero q] in
theorem red_level (h : (q:ℤ) ∣ n-cube X) : (q:ℤ) ∣ n-cube (red q X) := by
  have e (i) : X i ≡ red q X i [ZMOD (q:ℤ)] := Int.modEq_iff_dvd.mpr
    (by simpa using dvd_neg.mpr (red_mod q X i))
  have u : cube X ≡ cube (red q X) [ZMOD (q:ℤ)] :=
    (((e 0).pow 3).add ((e 1).pow 3)).add ((e 2).pow 3)
  exact Int.modEq_iff_dvd.mp (u.symm.trans (Int.modEq_iff_dvd.mpr h))

theorem check_of_precise (h : (q:ℤ)^2 ∣ cube Y-n) (b : sz Y^3 ≤ M*(q:ℤ)^4) :
    Checks n (24^3*8*(M+1)) q Y := by
  have k := NeZero.pos q
  have e : (q:ℤ) ∣ n-cube Y := by
    rw [←neg_sub]
    exact dvd_neg.mpr ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans h)
  choose W w using red_mod q Y
  have l : red q Y+(q:ℤ) • W = Y := by
    ext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,←w i]
    ring
  intro t
  exact test_of_precise (W:=W) (red_level e) (red_small k Y) (by rw [l];exact b) (by rw [l];exact h)

#print axioms red_level
#print axioms check_of_precise

end
end ThreeCubesResearch.LF
