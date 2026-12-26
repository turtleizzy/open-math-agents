import Dec26FixedKummer

/-! Integral sums of three cubes fixed by one automorphism.
The witnesses depend on the automorphism, and the theorem
even holds at levels congruent to 4 and 5 modulo 9. -/
namespace ThreeCubesResearch.Fixed
open Dec26GCIntersect

variable {R : Type*} [CommRing R]

theorem Rep.neg {n : ℤ} (h : Rep R n) : Rep R (-n) := by
  obtain ⟨x,y,z,e⟩ := h
  refine ⟨-x,-y,-z,?_⟩
  rw [Int.cast_neg,←e]
  ring

private theorem seeds [CharZero R] (D : Test R) (n : ℤ) : HasSeed R n ∨ HasSeed R (-n) := by
  have h : n=1+3*(n/3) ∨ -n=1+3*(-n/3) ∨ n=9*(n/9) ∨
      n=3+9*(n/9) ∨ -n=3+9*(-n/9) := by omega
  rcases h with e|e|e|e|e
  · exact .inl (e.symm ▸ plain_seed (R:=R) (n/3))
  · exact .inr (e.symm ▸ plain_seed (R:=R) (-n/3))
  · exact .inl (e.symm ▸ nine_seed (R:=R) (n/9))
  · exact .inl (e.symm ▸ hard_seed D (n/9))
  · exact .inr (e.symm ▸ hard_seed D (-n/9))

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem fixed_rep (n : ℤ) (σ : K ≃+* K) : Rep (fixed σ) n := by
  rcases root_or_fixed σ (n:fixed σ) with ⟨x,hx⟩ | ⟨w,hw,hf⟩
  · exact ⟨x,0,0,by simp [hx]⟩
  obtain ⟨D⟩ := fixed_test hw hf
  have hi : IsIntegral ℤ w :=
    IsIntegral.of_pow (by decide : 0<3) (by rw [hw.pow_eq_one]; exact isIntegral_one)
  let u : fixed σ := ⟨w,hi,hf⟩
  have hu : u^2+u+1=0 := by
    have h0 : u-1 ≠ 0 := sub_ne_zero.mpr fun e =>
      hw.ne_one (by decide) (congrArg Subtype.val e)
    have hp : u^3=1 := Subtype.ext hw.pow_eq_one
    apply mul_left_cancel₀ h0
    linear_combination hp
  have step' {m} (hm : HasSeed (fixed σ) m) : Rep (fixed σ) m := by
    obtain ⟨s,c,S⟩ := hm
    obtain ⟨k,hk,hr,hχ⟩ := adjust D hu S
    exact build S hu (span_multiple σ) D hk hr hχ
  rcases seeds D n with h|h
  · exact step' h
  · simpa using (step' h).neg

theorem one_automorphism (n : ℤ) (σ : K ≃+* K) :
    ∃ x y z : K, IsIntegral ℤ x ∧ IsIntegral ℤ y ∧ IsIntegral ℤ z ∧
      σ x=x ∧ σ y=y ∧ σ z=z ∧ x^3+y^3+z^3=(n:K) := by
  obtain ⟨x,y,z,h⟩ := fixed_rep n σ
  refine ⟨x,y,z,integral x,integral y,integral z,invariant x,invariant y,invariant z,?_⟩
  simpa using congrArg (fixed σ).subtype h

#print axioms one_automorphism

end ThreeCubesResearch.Fixed
