import Dec27NinthPencil

/-! The congruence test and the rational root conclusion at the original signed level. -/
namespace ThreeCubesResearch.Ninth
open SumOfThreeCubes

variable {n v L w x y z U V W : ℤ}

theorem integral {q : ℚ} (h : q^3+U*q^2+V*q+W=0) : ∃ i : ℤ, q=i := by
  obtain ⟨j,hj⟩ := Dec26GU.rat_root (x:=3*q+U) (s:=3*(U^2-3*V))
    (b:=9*U*V-2*U^3-27*W) (by push_cast;linear_combination 27*h)
  have he : (j-U)^3 = 3*(-U*(j-U)^2-3*V*(j-U)-9*W) := by
    have e : ((j:ℚ)-U)^3 = 3*(-U*((j:ℚ)-U)^2-3*V*((j:ℚ)-U)-9*W) := by
      rw [hj]
      linear_combination 27*h
    exact_mod_cast e
  obtain ⟨i,hi⟩ := Int.prime_three.dvd_of_dvd_pow (n:=3)
    (show 3∣(j-U)^3 by rw [he];exact dvd_mul_right ..)
  have t : (j:ℚ)-U=3*i := by exact_mod_cast hi
  exact ⟨i,by linear_combination (t-hj)/3⟩

theorem Pencil.solve (h : Pencil n v L x y z U V W) (ha : Arm n v L w)
    {q : ℚ} (hq : q^3+U*q^2+V*q+W=0) : IsSumOfThreeCubes n := by
  obtain ⟨i,rfl⟩ := integral hq
  have hi : i^3+U*i^2+V*i+W=0 := by exact_mod_cast hq
  have t := h.identity ha i
  rw [hi,mul_zero] at t
  exact ⟨_,_,_,(sub_eq_zero.mp t).symm⟩

theorem test_iff {K : ℤ} (hn : n≠0) :
    allowed n ↔ ∃ v L w, K<L ∧ Arm n v L w ∧
      ∀ M : ℕ, M≠0 → ∃ x y z U V W, Pencil n v L x y z U V W ∧ (M:ℤ)∣W := by
  constructor
  · intro a
    obtain ⟨v,L,w,h,hp⟩ := long n hn K
    exact ⟨v,L,w,hp,h,fun _ hm => construct h a hm⟩
  rintro ⟨v,L,w,_,_,g⟩
  apply (LocalSolutions.finite_iff n).mp
  intro m hm
  obtain ⟨x,y,z,U,V,W,h,k⟩ := g m hm
  have e : n ≡ (L*(x+y))^3+(L*(x-y))^3+z^3 [ZMOD (m:ℤ)] :=
    Int.modEq_iff_dvd.mpr (by
      change (m:ℤ) ∣ F (L*(x+y)) (L*(x-y)) z-n
      rw [h.const]
      exact dvd_mul_of_dvd_right k _)
  rw [←ZMod.intCast_eq_intCast_iff] at e
  push_cast at e
  exact ⟨_,_,_,e⟩

#print axioms integral
#print axioms Pencil.solve
#print axioms test_iff

end ThreeCubesResearch.Ninth
