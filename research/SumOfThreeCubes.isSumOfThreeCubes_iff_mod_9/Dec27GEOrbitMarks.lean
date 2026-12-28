import Dec27GEOrbitFamily

/-! Simultaneous integral quotient and square residues at the selected primes. -/
namespace ThreeCubesResearch.GURec.State.Shift.Orbit

variable {n u p a e Z : ℤ} {M : ℕ}

theorem level (he : e=1 ∨ e= -1) (hn : Admissible (n*e))
    (h : Across (weight n M) (n*e) a) (g : Aligned n M a e p u)
    (dv : u*p∣u^3+(a^3+1)*p^3-n) : ∃ Z : ℤ, n=u^3+(a^3+1)*p^3-3*u*p*Z := by
  have d : 3∣weight n M := by
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3∣6) _) _) _
  have m : (a:ZMod 3)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr ((h 3 d).2.1 rfl)
  obtain ⟨f,j⟩ := g 3 Nat.prime_three d
  have k : ((3:ℕ):ℤ)∣((3:ℕ):ℤ)^4 := by decide
  have b := (ZMod.intCast_eq_intCast_iff ..).mpr (f.of_dvd k)
  have c := (ZMod.intCast_eq_intCast_iff ..).mpr (j.of_dvd k)
  have t : (n:ZMod 3)*e≠1 := by
    intro eq
    rw [←Int.cast_mul,←Int.cast_one (R:=ZMod 3),ZMod.intCast_eq_intCast_iff] at eq
    unfold Int.ModEq at eq
    unfold Admissible at hn
    omega
  have ne : (e:ZMod 3)≠0 := by rcases he with rfl|rfl <;>simp
  obtain ⟨v,hv⟩ := dv
  have eq := congrArg (fun z : ℤ => (z:ZMod 3)) hv
  push_cast at c eq
  rw [m] at c eq
  rw [b,c] at eq
  have test : ∀ N E V : ZMod 3, N*E≠1 → E≠0 →
      (N-(0^3+1)*E)^3+(0^3+1)*E^3-N=(N-(0^3+1)*E)*E*V → V=0 := by decide
  have rv := test _ _ _ t ne eq
  obtain ⟨Z,hZ⟩ : (3:ℤ)∣v := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp rv
  exact ⟨Z,by linear_combination -hv-u*p*hZ⟩

theorem local_square (he : e=1 ∨ e= -1)
    (h : Across (weight n M) (n*e) a) (g : Aligned n M a e p u)
    (lev : n=u^3+(a^3+1)*p^3-3*u*p*Z)
    (q : ℕ) [Fact q.Prime] (dq : q∣weight n M) :
    IsSquare (((p^2-4*u*(a*u+a^2*p+Z):ℤ)):ℤ_[q]) := by
  let D := p^2-4*u*(a*u+a^2*p+Z)
  have mult : 3*p*D=4*n-4*(u+a*p)^3-p^3 := by
    unfold D
    linear_combination -4*lev
  apply (h q dq).2.2 D
  obtain ⟨f,j⟩ := g q Fact.out dq
  rw [←Int.natCast_pow,←ZMod.intCast_eq_intCast_iff] at f j ⊢
  have eq := congrArg (fun z : ℤ => (z:ZMod (q^4))) mult
  unfold V
  push_cast at eq j ⊢
  rw [f,j] at eq
  rcases he with rfl|rfl
  · push_cast at eq ⊢
    linear_combination eq
  · push_cast at eq ⊢
    linear_combination -eq

#print axioms level
#print axioms local_square
end ThreeCubesResearch.GURec.State.Shift.Orbit
