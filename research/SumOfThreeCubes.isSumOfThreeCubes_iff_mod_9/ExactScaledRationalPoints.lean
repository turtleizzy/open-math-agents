import BoundedScaledDenominators

/-! Primewise projective primitivity gives the exact set of integers that
clear every coordinate. No individual numerator has to be a unit everywhere. -/
namespace ThreeCubesResearch.ExactScaledRationalPoints
open ScaledTargetDenominators ScaledDenominatorCriterion BoundedScaledDenominators

theorem clears {N : ℕ} (pos : 0<N) (X : Fin 3 → ℤ)
    (primitive : ∀p : ℕ, p.Prime → p∣N → ∃i : Fin 3, ¬(p:ℤ)∣X i) (h : ℤ) :
    (∀i : Fin 3, ∃ z : ℤ, (h:ℚ)*((X i:ℚ)/(N:ℚ))=z) ↔ (N:ℤ)∣h := by
  let g : ℤ := Int.gcd (X 1) (X 2)
  let G := Int.gcd (X 0) g
  have div (i : Fin 3) : (G:ℤ)∣X i := by
    fin_cases i
    · exact Int.gcd_dvd_left _ _
    · exact (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _)
    · exact (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right _ _)
  have cop : IsCoprime (N:ℤ) (G:ℤ) := Nat.isCoprime_iff_coprime.mpr <| Nat.coprime_of_dvd fun p hp pd pg => by
    obtain ⟨i,unit⟩ := primitive p hp pd
    exact unit ((show (p:ℤ)∣(G:ℤ) by exact_mod_cast pg).trans (div i))
  have nq : (N:ℚ)≠0 := by exact_mod_cast pos.ne'
  constructor
  · intro all
    have clear (i : Fin 3) : (N:ℤ)∣h*X i := by
      obtain ⟨z,hz⟩ := all i
      have hz' : (h:ℚ)*(X i:ℚ)=(N:ℚ)*z := by
        field_simp at hz
        simpa [mul_comm] using hz
      exact ⟨z,by exact_mod_cast hz'⟩
    have join (a b : ℤ) (da : (N:ℤ)∣h*a) (db : (N:ℤ)∣h*b) : (N:ℤ)∣h*(Int.gcd a b:ℤ) := by
      rw [Int.gcd_eq_gcd_ab,mul_add,←mul_assoc,←mul_assoc]
      exact dvd_add (dvd_mul_of_dvd_left da _) (dvd_mul_of_dvd_left db _)
    exact cop.dvd_of_dvd_mul_right (join _ _ (clear 0) (join _ _ (clear 1) (clear 2)))
  · rintro ⟨k,rfl⟩ i
    refine ⟨k*X i,?_⟩
    push_cast
    field_simp

/-- The denominator conclusion expressed directly for rational points. -/
def RationalResult (kind : ℕ → Prop) (n : ℤ) (D M : ℕ) (r : ℤ) (L : ℕ) : Prop :=
  ∃ (q : ℕ) (v : Fin 3 → ℚ), L<q ∧ kind q ∧ (q:ZMod M)=r ∧ D.Coprime q ∧
    (∀p : ℕ, p.Prime → p∣q → L<p) ∧ v 0^3+v 1^3+v 2^3=n ∧
    ∀h : ℤ, (∀i : Fin 3, ∃z : ℤ, (h:ℚ)*v i=z) ↔ ((D*q:ℕ):ℤ)∣h

theorem rational {kind : ℕ → Prop} {n r : ℤ} {D M L : ℕ} (dp : 0<D)
    (points : Result kind n D M r L) : RationalResult kind n D M r L := by
  obtain ⟨q,X,lo,kind,cl,co,rough,rep,prim⟩ := points
  let N := D*q
  have np : 0<N := Nat.mul_pos dp (by omega)
  let v (i : Fin 3) := (X i:ℚ)/(N:ℚ)
  refine ⟨q,v,lo,kind,cl,co,rough,?_,clears np X prim⟩
  change ((X 0:ℚ)/N)^3+((X 1:ℚ)/N)^3+((X 2:ℚ)/N)^3=(n:ℚ)
  have h : (X 0:ℚ)^3+(X 1:ℚ)^3+(X 2:ℚ)^3=(n:ℚ)*(N:ℚ)^3 := by exact_mod_cast rep
  field_simp [show (N:ℚ)≠0 by exact_mod_cast np.ne']
  simpa [mul_comm] using h

theorem integer {kind : ℕ → Prop} {n r : ℤ} {D M L : ℕ} (dp : 0<D)
    (points : RationalResult kind n D M r L) : Result kind n D M r L := by
  obtain ⟨q,v,lo,k,cl,co,rough,rep,period⟩ := points
  let N := D*q
  have np : 0<N := Nat.mul_pos dp (by omega)
  obtain ⟨X,hX⟩ := Classical.axiomOfChoice ((period (N:ℤ)).mpr dvd_rfl)
  change ∀i : Fin 3, (N:ℚ)*v i=(X i:ℚ) at hX
  have eqn : (X 0:ℚ)^3+(X 1:ℚ)^3+(X 2:ℚ)^3=(n:ℚ)*(N:ℚ)^3 := by
    rw [←hX 0,←hX 1,←hX 2]
    linear_combination (N:ℚ)^3*rep
  refine ⟨q,X,lo,k,cl,co,rough,by exact_mod_cast eqn,?_⟩
  intro p hp dv
  by_contra! all
  obtain ⟨w,pw⟩ := dv
  change N=p*w at pw
  have wp : 0<w := Nat.pos_of_ne_zero fun zero => by
    rw [zero,mul_zero] at pw
    exact np.ne' pw
  have proper : w<N := by
    have h := Nat.mul_lt_mul_of_pos_right hp.one_lt wp
    simpa only [one_mul,←pw] using h
  have common : ∀i : Fin 3, ∃ z : ℤ, (w:ℚ)*v i=z := by
    intro i
    obtain ⟨z,ez⟩ := all i
    refine ⟨z,?_⟩
    apply mul_left_cancel₀ (show (p:ℚ)≠0 by exact_mod_cast hp.ne_zero)
    have hx := hX i
    change (N:ℚ)*v i=(X i:ℚ) at hx
    have pz : (N:ℚ)=(p:ℚ)*w := by exact_mod_cast pw
    rw [pz,ez] at hx
    simpa [mul_assoc] using hx
  have wn : N∣w := by exact_mod_cast (period (w:ℤ)).mp common
  exact (Nat.not_le_of_gt proper) (Nat.le_of_dvd wp wn)

theorem bounded_iff (n : ℤ) (D M : ℕ) (dp : 0<D) (mp : 0<M) (r : ℤ)
    (unit : IsCoprime (M:ℤ) r) (L : ℕ) (large : 3≤L) :
    RationalResult FewFactors n D M r L ↔ 3∣D ∨ Admissible n :=
  (Iff.intro (integer dp) (rational dp)).trans (exact_iff n D M dp mp r unit L large)

#print axioms clears
#print axioms bounded_iff
end ThreeCubesResearch.ExactScaledRationalPoints
