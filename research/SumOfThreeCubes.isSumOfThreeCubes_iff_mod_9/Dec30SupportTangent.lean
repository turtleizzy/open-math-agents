import Dec30AxesInput

/-! Tangency holds at arbitrary moduli, independently of the denominator primes. -/
namespace ThreeCubesResearch.Support

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder Axes
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

theorem tangent_plane (f : Fixed n D A E T) (h : Frozen b D A T) :
    ∃ N : ℕ, ∀ B : ℕ, N≤ B → polar (A-D • T (multipleAt E B)) A=0 ∧
      (B:ℤ)∣cube (T (multipleAt E B))-n := by
  have gnn := sz_nonneg (Grad A)
  obtain ⟨M,H⟩ := h (sz (Grad A)^(10*b)) (by positivity)
  refine ⟨M+1,?_⟩
  intro B l
  have bp : 0< B := by omega
  let q := multipleAt E B
  have ep := f.pos
  have qp : 0< q := by unfold q multipleAt;positivity
  have lb : B≤ q := Nat.le_mul_of_pos_left _ (by omega : 0<1+E*B)
  have ub : (B:ℤ)^2≤(q:ℤ) := by
    have u := Nat.le_mul_of_pos_left B ep
    rw [sq]
    exact_mod_cast Nat.mul_le_mul_right B (show B≤1+E*B by omega)
  constructor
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

theorem tangent_mod (f : Fixed n D A E T) (h : Frozen b D A T)
    {q : ℕ} (a : 0< B) (c : 0< q) (s : B∣q) :
    (B:ℤ)∣polar (A-D • T q) A := by
  obtain ⟨N,r⟩ := tangent_plane f h
  let K := (N+1)*B
  have k : N≤ K := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ a)
  let X := T (multipleAt E K)
  have t : polar (A-D • X) A=0 := (r _ k).1
  have o : 0< multipleAt E K := by unfold multipleAt K;positivity
  have w (i : Fin 3) := f.common a o c
    (dvd_trans (show B∣K from dvd_mul_left ..) (dvd_mul_left _ _)) s i
  have h1 : ∀ i, (B:ℤ)∣X i-T q i := w
  obtain ⟨u,d0⟩ := h1 0
  obtain ⟨v,d1⟩ := h1 1
  obtain ⟨w,d2⟩ := h1 2
  refine ⟨D*(u*A 0^2+v*A 1^2+w*A 2^2),?_⟩
  simp only [polar,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at t ⊢
  linear_combination t+D*A 0^2*d0+D*A 1^2*d1+D*A 2^2*d2

#print axioms tangent_plane
#print axioms tangent_mod

end ThreeCubesResearch.Support
