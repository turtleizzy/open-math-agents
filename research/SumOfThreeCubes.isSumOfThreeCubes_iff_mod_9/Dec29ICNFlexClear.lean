import Dec29ICNFlexPair

/-! Expressing a ratio of two relative norms by one integral norm and a cube. -/
noncomputable section
namespace ThreeCubesResearch.ICN.Section.Flex

theorem one_norm {K : Type*} [Field K] {n x y : K} (h : Shares n x y) (hy : y≠0) :
    ∃ a b c : K, x=y*norm n a b c := by
  obtain ⟨q,a,b,c,d,e,f,rfl,rfl⟩ := h
  have nz := (mul_ne_zero_iff.mp hy).2
  let k := norm n d e f
  let j := (d^2-n*e*f)/k
  let l := (n*f^2-d*e)/k
  let m := (e^2-d*f)/k
  have hi : norm n d e f * norm n j l m=1 := by
    have hk : k≠0 := nz
    change k * norm n ((d^2-n*e*f)/k) ((n*f^2-d*e)/k) ((e^2-d*f)/k) = 1
    unfold norm
    field_simp
    unfold k norm
    ring
  refine ⟨a*j+n*(b*m+c*l),a*l+b*j+n*c*m,a*m+b*l+c*j,?_⟩
  rw [← norm_mul]
  linear_combination -q*norm n a b c * hi

variable {R : Type*} [CommRing R] [IsDomain R]

def Integral (n x y : R) : Prop :=
  ∃ a b c s : R, s≠0 ∧ x*s^3=y*norm n a b c

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private theorem single (R : Type*) [CommRing R] [IsDomain R] [Algebra R K]
    [IsFractionRing R K] (a : K) :
    ∃ s u : R, s≠0 ∧ algebraMap R K u=algebraMap R K s*a := by
  obtain ⟨u,s,hs,h⟩ := IsFractionRing.div_surjective R a
  have nz := nonZeroDivisors.ne_zero hs
  exact ⟨s,u,nz,by rw [mul_comm]; exact (div_eq_iff
    (mt IsFractionRing.to_map_eq_zero_iff.mp nz)).mp h⟩

theorem clear {n x y : R} (h : Shares (algebraMap R K n) (algebraMap R K x) (algebraMap R K y))
    (hy : y≠0) : Integral n x y := by
  obtain ⟨a,b,c,h⟩ := one_norm h (mt IsFractionRing.to_map_eq_zero_iff.mp hy)
  obtain ⟨s,u,hs,hu⟩ := single R a
  obtain ⟨t,v,ht,hv⟩ := single R b
  obtain ⟨w,j,hw,hj⟩ := single R c
  refine ⟨u*t*w,s*v*w,s*t*j,s*t*w,mul_ne_zero (mul_ne_zero hs ht) hw,?_⟩
  apply IsFractionRing.injective R K
  simp only [norm,map_mul,map_sub,map_add,map_pow,map_ofNat,hu,hv,hj,h]
  ring

#print axioms one_norm
#print axioms clear
end ThreeCubesResearch.ICN.Section.Flex
