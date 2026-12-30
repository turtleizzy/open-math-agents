import Dec30LFHeight

/-! Cubic height is controlled by tests with radius comparable to the two-thirds power of the modulus. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Stride FX.Mesh DyadicCount LC

variable {n C M : ℤ} {j Q H : ℕ} {X Y Z W : Vec} {T : ℕ → Vec}

def Test (n C : ℤ) (q : ℕ) [NeZero q] (X : Vec) : Prop :=
  ∀ r : ℤ, 0 < r → C*r^3 ≤ (q:ℤ)^2 → Arc r (linear q X) (carry n q X)

omit [NeZero q] in
theorem radius (p : 0 < C) (h : C ≤ (q:ℤ)^2) :
    ∃ r : ℤ, 0 < r ∧ C*r^3 ≤ (q:ℤ)^2 ∧ (q:ℤ)^2 ≤ 8*C*r^3 := by
  have f : ∃ i : ℕ, (q:ℤ)^2 < C*(i:ℤ)^3 := by
    refine ⟨q^2+1,?_⟩
    push_cast
    exact (show (q:ℤ)^2 < (q:ℤ)^2+1 by omega).trans_le
      ((le_self_pow₀ (by nlinarith) (by decide : (3:ℕ) ≠ 0)).trans
        (le_mul_of_one_le_left (by positivity) (by omega)))
  have k := Nat.find_spec f
  cases u : Nat.find f with
  | zero => rw [u] at k; simp at k;omega
  | succ i =>
    rw [u,Nat.cast_succ] at k
    have t : C*(i:ℤ)^3 ≤ (q:ℤ)^2 := le_of_not_gt (Nat.find_min f (show i < Nat.find f by omega))
    have a : 0 < i := by
      by_contra! w
      rw [show i=0 by omega] at k
      simp at k
      omega
    refine ⟨i,by exact_mod_cast a,t,k.le.trans ?_⟩
    have y := pow_le_pow_left₀ (by positivity) (show (i:ℤ)+1 ≤ 2*i by omega) 3
    rw [mul_pow] at y
    linarith only [mul_le_mul_of_nonneg_left y p.le]

theorem test_of_precise (s : (q:ℤ) ∣ n-cube X) (l : sz X ≤ q)
    (h : sz (X+(q:ℤ) • W)^3 ≤ M*(q:ℤ)^4)
    (e : (q:ℤ)^2 ∣ cube (X+(q:ℤ) • W)-n) :
    Test n (24^3*8*(M+1)) q X := by
  have g := correction_small h l
  intro r p k
  apply arc_of_correction s p _ e
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity : 0 ≤ (q:ℤ))
  have t := mul_le_mul_of_nonneg_left g (show 0 ≤ (24*r)^3 by positivity)
  linarith only [t,mul_le_mul_of_nonneg_right k (Nat.cast_nonneg (α:=ℤ) q)]

theorem Test.recover (h : Test n C q X) (s : (q:ℤ) ∣ n-cube X)
    (l : sz X ≤ q) (p : 0 < C) (b : C ≤ (q:ℤ)^2) :
    ∃ Y : Vec, FX.Mesh.congr q Y X ∧ (q:ℤ)^2 ∣ cube Y-n ∧
      sz Y^3 ≤ 8*(8*C+1)*(q:ℤ)^4 := by
  obtain ⟨r,t,w,g⟩ := radius p b
  obtain ⟨W,k,v⟩ := carry_lift s t (h r t w)
  refine ⟨_,fun i => ?_,v,corrected_size l ?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_cancel_left]
    exact dvd_mul_right _ _
  have d := sz_nonneg W
  apply le_of_mul_le_mul_left _ (pow_pos t 3)
  have y := pow_le_pow_left₀ (by positivity) k.le 3
  linarith only [y,mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (α:=ℤ) q)]

#print axioms test_of_precise
#print axioms Test.recover

end
end ThreeCubesResearch.LF
