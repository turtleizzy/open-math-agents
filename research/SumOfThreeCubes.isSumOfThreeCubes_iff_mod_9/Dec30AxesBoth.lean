import Dec30AxesSmooth

/-! Tangency and exclusion at all sufficiently large mixed moduli. -/
namespace ThreeCubesResearch.Axes

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

theorem tangent (f : Fixed n D A E T) (bad : Twin D A E p ℓ) (h : Frozen b D A T) :
    ∃ N : ℕ, ∀ B : ℕ, N≤ B → Smooth p ℓ B → Contact n D A (T (multipleAt E B)) B := by
  have gnn := sz_nonneg (Grad A)
  obtain ⟨M,H⟩ := h (sz (Grad A)^(10*b)) (by positivity)
  refine ⟨M+1,?_⟩
  intro B l eq
  have bp : 0< B := by omega
  let q := multipleAt E B
  have ep := f.pos
  have qp : 0< q := by unfold q multipleAt;positivity
  have lb : B≤ q := Nat.le_mul_of_pos_left _ (by omega : 0<1+E*B)
  have ub : (B:ℤ)^2≤(q:ℤ) := by
    have u := Nat.le_mul_of_pos_left B ep
    rw [sq]
    exact_mod_cast Nat.mul_le_mul_right B (show B≤1+E*B by omega)
  refine ⟨f.level,?_,?_,eq.coprime bad _ bad.left.pa bad.right.pa,eq.difference bad _,bad.left.nc⟩
  · let v := (B:ℤ) • Grad A
    have right : ∀ i, (B:ℤ)∣v i-0*(T q i)^2 := fun i => by simp [v]
    have co : IsCoprime (↑(1+E*B:ℕ):ℤ) (B:ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast,mul_comm E]
      exact (step_coprime E B).symm
    have a : Seven.parallel q v (T q) :=
      f.parallel bp (by omega) ⟨B,rfl⟩ co (k:=(B:ℤ)) (fun i => by simp [v,Grad]) right
        (fun i => by simp [q,multipleAt])
    have d : sz v^(10*b)≤ sz (Grad A)^(10*b)*(q:ℤ)^(6*b+1) := by
      unfold v
      rw [sc_sz,abs_of_pos (by positivity : 0<(B:ℤ)),mul_comm,mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (pow_le_pow_right₀ (by omega : 1≤(B:ℤ)) (by omega : (10*b)≤2*(6*b+1))).trans
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) ub _
    have g := H q (by omega) v a d
    rw [show dot v (D • T q-A)= -(B:ℤ)*polar (A-D • T q) A by simp [v,Grad,dot,polar];ring] at g
    exact (mul_eq_zero.mp g).resolve_left (by omega)
  · exact (Int.natCast_dvd_natCast.mpr (dvd_mul_left B (1+E*B))).trans
      ((dvd_pow_self _ (by decide : 2≠0)).trans (f.row.precise q qp))

theorem exclusion (f : Fixed n D A E T) (bad : Twin D A E p ℓ) (h : Frozen b D A T) (pb : 0< b)
    (K : ℤ) (kn : 0≤ K) : ∃ N : ℕ, ∀ X : ℕ, N≤ X → Smooth p ℓ X →
      ∀ w : ℕ, 0< w → X^(depth b)∣w → Contact n D A (T w) (X^(depth b)) → Unavailable b A (T w) E X K := by
  have wn := weight_nn A
  obtain ⟨L,y⟩ := h ((Switch.weight A*K)^(10*b)) (by positivity)
  refine ⟨L+(|coeff A 0|^2*K).natAbs+1,?_⟩
  intro X xl be w wp wb r m j z nz mark u d g G k hu a c lg dv pg kz lm lj lk
  let B := X^(depth b)
  have x : 0< X := by omega
  have bp : 0< B := pow_pos x _
  have gp : 0< g := (pow_pos x d).trans_le lg
  have small : X≤ X^(depth b) :=
    (pow_one X).symm.le.trans (pow_le_pow_right₀ (by omega) (scale_eqs pb).1)
  have ql : L≤ g*B := (show L≤ X by omega).trans (small.trans (Nat.le_mul_of_pos_left B gp))
  have co : IsCoprime (g:ℤ) (B:ℤ) := (be.pow _).away bad c
  obtain ⟨t,r1,r2,r3⟩ := mark
  have cd : (B:ℤ)∣k-G*(t*T w 0^2) := by
    rw [show k-G*(t*T w 0^2)=(k-G*z)+G*(z-t*T w 0^2) by ring]
    exact dvd_add (by simpa only [B,Nat.cast_pow] using kz) (dvd_mul_of_dvd_right r3 _)
  have eq := f.common bp (by positivity : 0< g*B) wp (dvd_mul_left _ _) wb
  have right := right_mod r1 r2 cd
  have par := pair_parallel f bp gp c co (left_mod dv A _ _ _) right eq
  have v := short_lift pg lm lj lk A
  rw [←mul_assoc] at v
  have ne := marked_nonzero r pg nz r1 r2 lm lj
    (strict_cost (K:=K) x (by omega) rfl hu)
  exact transfer_nonzero right ne eq
    (y _ ql _ par (cheap_cost x rfl a lg (by positivity) v))

#print axioms tangent
#print axioms exclusion

end ThreeCubesResearch.Axes
