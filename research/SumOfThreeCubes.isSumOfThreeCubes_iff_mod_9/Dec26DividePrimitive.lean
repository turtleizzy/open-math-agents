import Dec26DivideTest

/-! For primitive divisors away from three, even the divisibility
of norms in the canonical test follows from a scalar congruence. -/
namespace ThreeCubesResearch.NormDivision
open EisensteinResidual QuadraticAlgebra

def Primitive (L : Eis) : Prop := IsCoprime L.re L.im ∧ ¬3∣sum L

theorem Primitive.nz {L : Eis} (h : Primitive L) : L≠0 := by
  intro e
  apply h.2
  simp [sum,e]

theorem Primitive.coprime {L : Eis} (h : Primitive L) :
    IsCoprime L.norm (L.re-2*L.im) := by
  have hi : IsCoprime (L.re-2*L.im) L.im := by
    simpa only [neg_mul,sub_eq_add_neg] using h.1.add_mul_right_left (-2)
  have ht : IsCoprime 3 (L.re-2*L.im) := by
    apply Int.prime_three.coprime_iff_not_dvd.mpr
    intro bad
    apply h.2
    rw [show sum L=(L.re-2*L.im)+3*L.im by unfold sum;ring]
    exact dvd_add bad (dvd_mul_right _ _)
  have hn : L.norm=3*L.im^2+(L.re-2*L.im)*(L.re+L.im) := by
    rw [norm_formula];ring
  rw [hn]
  exact (ht.mul_left hi.symm.pow_left).add_mul_left_left _

theorem clear {A L : Eis} (h : Primitive L)
    (e : L.norm∣sum (A*star L)) :
    L.norm∣(A*star L).re ∧ L.norm∣(A*star L).im := by
  have eq : (L.re-2*L.im)*(A*star L).im =
      A.im*L.norm-L.im*sum (A*star L) := by
    rw [norm_formula,scalar,im_mul,re_star,im_star]
    ring
  have hi : L.norm∣(A*star L).im := by
    apply h.coprime.dvd_of_dvd_mul_left
    rw [eq]
    exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right e _)
  exact ⟨(dvd_add_left hi).mp e,hi⟩

theorem primitive_dvd_iff {A L : Eis} (h : Primitive L) :
    L∣A ↔ L.norm∣sum (A*star L) := by
  constructor
  · rintro ⟨C,rfl⟩
    refine ⟨sum C,?_⟩
    rw [mul_comm L, mul_assoc, ← algebraMap_norm_eq_mul_star]
    simp [sum,re_mul,im_mul]
    ring
  · intro e
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := clear h e
    let C : Eis := ⟨x,y⟩
    have st : star L≠0 := fun hs => h.nz (by simpa using congrArg star hs)
    refine ⟨C,mul_right_cancel₀ st ?_⟩
    rw [mul_comm L,mul_assoc,← algebraMap_norm_eq_mul_star]
    ext
    · simpa [C,re_mul,mul_comm] using hx
    · simpa [C,im_mul,mul_comm] using hy

theorem primitive_hit {A L : Eis} {R m : ℤ} (h : Primitive L)
    (he : R=m*A.norm) (eq : sum (A*star L)=m*L.norm^2) : Hit R m := by
  have d := (primitive_dvd_iff (A:=A) h).mpr
    (show L.norm∣sum (A*star L) from ⟨m*L.norm,by rw [eq];ring⟩)
  exact ⟨A,L,he,h.nz,map_dvd QuadraticAlgebra.norm d,(scalar A L).symm.trans eq⟩

/-- A modulus multiplied by the norm of the divisor tests the
unscaled trace after exact division. -/
theorem primitive_offset_iff {A L : Eis} {s : ℤ} (h : Primitive L) :
    sum (A*star L)=s*L.norm ↔ ∃ C : Eis, A=C*L ∧ sum C=s := by
  constructor
  · intro e
    obtain ⟨C,hC⟩ := (primitive_dvd_iff (A:=A) h).mpr ⟨s,e.trans (mul_comm _ _)⟩
    refine ⟨C,hC.trans (mul_comm _ _),?_⟩
    rw [hC,mul_comm L,mul_assoc,← algebraMap_norm_eq_mul_star] at e
    simp [sum,re_mul,im_mul] at e
    unfold sum
    apply mul_right_cancel₀ (norm_pos h.nz).ne'
    linear_combination e
  · rintro ⟨C,rfl,rfl⟩
    rw [mul_assoc,← algebraMap_norm_eq_mul_star]
    simp [sum,re_mul,im_mul]
    ring

#print axioms primitive_dvd_iff
#print axioms primitive_hit
#print axioms primitive_offset_iff

end ThreeCubesResearch.NormDivision
