import Dec29SwitchLarge

/-! Tangency at the rational center is forced at every sufficiently large power of a bad prime. -/
namespace ThreeCubesResearch.Switch

open Stride RootBarrier Seven FX.Mesh

variable {n D : ℤ} {A : Vec} {E p : ℕ} {T : ℕ → Vec}

def multipleAt (E B : ℕ) := (1+E*B)*B

theorem atPlane (f : Fixed n D A E T) (b : Bad D A E p) (h : Pinned D A T) :
    ∃ N : ℕ, ∀ B : ℕ, N≤ B → ∀ e : ℕ, B=p^e → Contact n D A (T (multipleAt E B)) B := by
  obtain ⟨M,H⟩ := h (sz (Grad A)^500) (by positivity)
  refine ⟨M+1,?_⟩
  intro B l e eq
  have bp : 0< B := by omega
  let q := multipleAt E B
  have ep := f.pos
  have qp : 0< q := by unfold q multipleAt;positivity
  have lb : B≤ q := Nat.le_mul_of_pos_left _ (by omega : 0<1+E*B)
  have ub : (B:ℤ)^2≤(q:ℤ) := by
    have u := Nat.le_mul_of_pos_left B ep
    rw [sq]
    exact_mod_cast Nat.mul_le_mul_right B (show B≤1+E*B by omega)
  refine ⟨f.level,?_,?_,b.localCoprime eq _ b.pa,?_,b.nc⟩
  · let v := (B:ℤ) • Grad A
    have right : ∀ i, (B:ℤ)∣v i-0*(T q i)^2 := fun i => by simp [v]
    have co : IsCoprime (↑(1+E*B:ℕ):ℤ) (B:ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast,mul_comm E]
      exact (step_coprime E B).symm
    have a : Seven.parallel q v (T q) :=
      f.parallel bp (by omega) ⟨B,rfl⟩ co (k:=(B:ℤ)) (fun i => by simp [v,Grad]) right
        (fun i => by simp [q,multipleAt])
    have d : sz v^500≤ sz (Grad A)^500*(q:ℤ)^307 := by
      unfold v
      rw [sc_sz,abs_of_pos (by positivity : 0<(B:ℤ)),mul_comm,mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (pow_le_pow_right₀ (by omega : 1≤(B:ℤ)) (by decide : 500≤2*307)).trans
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) ub _
    have g := H q (by omega) v a d
    rw [show dot v (D • T q-A)= -(B:ℤ)*polar (A-D • T q) A by simp [v,Grad,dot,polar];ring] at g
    exact (mul_eq_zero.mp g).resolve_left (by omega)
  · exact (Int.natCast_dvd_natCast.mpr (dvd_mul_left B (1+E*B))).trans
      ((dvd_pow_self _ (by decide : 2≠0)).trans (f.row.precise q qp))
  · apply b.localCoprime eq
    intro r
    have d := dvd_add r (dvd_mul_of_dvd_left b.pd (T q 0))
    rw [sub_add_cancel] at d
    exact b.pa d

#print axioms atPlane

end ThreeCubesResearch.Switch
