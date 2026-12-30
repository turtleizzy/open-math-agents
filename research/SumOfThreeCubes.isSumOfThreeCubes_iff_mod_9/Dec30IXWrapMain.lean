import Dec30IXWrapLift
import Dec30IXResidueMain

/-! A characteristic-zero multiplicity bound with overlap of the two outside blocks. -/
namespace ThreeCubesResearch.IX.Wrap

open Polynomial IsLocalRing
open ThreeCubesResearch.IX.Residue

variable {K : Type*} [Field K] [CharZero K]

theorem wrap_bound {p d h : ℕ} (hp : p.Prime) (ho : 3 < p) (hh : 0 < h) (hh' : h ≤ p)
    {a b f : K[X]} (hf : f ≠ 0)
    (da : a.natDegree < p+h) (db : b.natDegree < p-1) (df : f.natDegree < p-1)
    (ca : X^h ∣ a) (cf : X^h ∣ f)
    (cb : (X-1)^h ∣ b) (hdiv : f*(X-1)^h ∣ X^d * (a*b)) :
    ¬ (X - 1)^(2*p) ∣ X^(2*p) * a + b - X^p * f := by
  classical
  intro hd
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨V,hp'⟩ := ring_at_prime K hp
  let s := a.coeffs ∪ (b.coeffs ∪ f.coeffs)
  have hs : s.Nonempty := (coeffs_nonempty_iff.mpr hf).mono (by
    intro x hx
    exact Finset.mem_union_right _ (Finset.mem_union_right _ hx))
  obtain ⟨x,hx,hmax⟩ := s.exists_max_image V.valuation hs
  simp only [s, Finset.mem_union] at hx
  have hx0 : x ≠ 0 := hx.elim nonzero_of_coeff (fun h' => h'.elim nonzero_of_coeff nonzero_of_coeff)
  obtain ⟨a',ha,da',ha'⟩ := divide_coeffs V hx0 (a:=a) (fun y hy =>
    hmax y (Finset.mem_union_left _ hy))
  obtain ⟨b',hb,db',hb'⟩ := divide_coeffs V hx0 (a:=b) (fun y hy =>
    hmax y (Finset.mem_union_right _ (Finset.mem_union_left _ hy)))
  obtain ⟨f',hF,df',hF'⟩ := divide_coeffs V hx0 (a:=f) (fun y hy =>
    hmax y (Finset.mem_union_right _ (Finset.mem_union_right _ hy)))

  have hm : (X - (1 : V[X])).Monic := by simpa using monic_X_sub_C (1 : V)
  refine no_wrap_local ho hp' hh hh' (a:=a') (b:=b') (f:=f') (d:=d)
    (da' ▸ da) (db' ▸ db) (df' ▸ df) ?_ ?_ (hx.imp ha' (fun h' => h'.imp hb' hF')) ?_ ?_ ?_
  · apply (map_dvd_map (algebraMap V K) (IsFractionRing.injective V K) (monic_X.pow _)).mp
    rw [Polynomial.map_pow, map_X, ha]
    exact dvd_mul_of_dvd_right ca _
  · apply (map_dvd_map (algebraMap V K) (IsFractionRing.injective V K) (monic_X.pow _)).mp
    rw [Polynomial.map_pow, map_X, hF]
    exact dvd_mul_of_dvd_right cf _
  · apply (map_dvd_map (algebraMap V K) (IsFractionRing.injective V K) (hm.pow _)).mp
    rw [Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_one, hb]
    exact dvd_mul_of_dvd_right cb _
  · intro hprim
    let : NormalizedGCDMonoid V := Classical.choice inferInstance
    apply (hprim.mul (hm.pow h).isPrimitive).dvd_of_fraction_map_dvd_fraction_map (K:=K)
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
      map_X, Polynomial.map_one, ha, hb, hF]
    convert mul_dvd_mul (dvd_mul_right (C x⁻¹) (C x⁻¹)) hdiv using 1 <;> ring
  · apply (map_dvd_map (algebraMap V K) (IsFractionRing.injective V K) (hm.pow _)).mp
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one,
      Polynomial.map_mul, Polynomial.map_add, ha, hb, hF]
    convert dvd_mul_of_dvd_right hd (C x⁻¹) using 1
    ring

#print axioms wrap_bound

/-- The same bound at every nonzero root. -/
theorem wrap_bound_at {p d h : ℕ} (hp : p.Prime) (ho : 3 < p) (hh : 0 < h) (hh' : h ≤ p)
    {a b f : K[X]} (hf : f ≠ 0)
    (da : a.natDegree < p+h) (db : b.natDegree < p-1) (df : f.natDegree < p-1)
    (ca : X^h ∣ a) (cf : X^h ∣ f)
    {r : K} (hr : r ≠ 0) (cb : (X-C r)^h ∣ b) (hdiv : f*(X-C r)^h ∣ X^d * (a*b)) :
    ¬ (X - C r)^(2*p) ∣ X^(2*p) * a + b - X^p * f := by
  have unit : IsUnit (C r) := (isUnit_iff_ne_zero.mpr hr).map C
  have dcomp (x : K[X]) : (x.comp (C r * X)).natDegree = x.natDegree := by
    rw [natDegree_comp, natDegree_C_mul hr, natDegree_X, mul_one]
  have mcomp {x y : K[X]} (h : x ∣ y) :
      x.comp (C r * X) ∣ y.comp (C r * X) := by
    obtain ⟨q,rfl⟩ := h
    exact ⟨q.comp (C r * X),mul_comp _ _ _⟩
  intro hd
  apply wrap_bound hp ho hh hh'
    (a:= C r ^ (2*p) * a.comp (C r * X)) (b:= b.comp (C r * X))
    (f:= C r ^ p * f.comp (C r * X)) (d:=d)
  · exact mul_ne_zero (unit.pow p).ne_zero
      (mt (comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hr)).mp hf)
  · rwa [← map_pow, natDegree_C_mul (pow_ne_zero _ hr), dcomp]
  · rwa [dcomp]
  · rwa [← map_pow, natDegree_C_mul (pow_ne_zero _ hr), dcomp]
  · have h' := mcomp ca
    rw [pow_comp,X_comp,mul_pow] at h'
    exact dvd_mul_of_dvd_right ((dvd_mul_left _ _).trans h') _
  · have h' := mcomp cf
    rw [pow_comp,X_comp,mul_pow] at h'
    exact dvd_mul_of_dvd_right ((dvd_mul_left _ _).trans h') _
  · have h' := mcomp cb
    rw [pow_comp,sub_comp,X_comp,C_comp,show C r * X - C r = C r * (X-1) by ring,mul_pow] at h'
    exact (dvd_mul_left _ _).trans h'
  · have h' := mcomp hdiv
    simp only [mul_comp, pow_comp, X_comp, sub_comp, C_comp, mul_pow] at h'
    rw [show C r * X - C r = C r * (X-1) by ring, mul_pow,
      mul_assoc (C r ^ d), (unit.pow d).dvd_mul_left] at h'
    have h'' := (mul_dvd_mul (dvd_refl _) (dvd_mul_left _ _)).trans h'
    convert mul_dvd_mul ((unit.pow p).dvd : C r ^ p ∣ C r ^ (2*p)) h'' using 1 <;> ring
  · have h' := mcomp hd
    simp only [pow_comp, sub_comp, add_comp, mul_comp, X_comp, C_comp, mul_pow] at h'
    rw [show C r * X - C r = C r * (X-1) by ring, mul_pow] at h'
    convert (dvd_mul_left ((X-1)^(2*p)) (C r ^ (2*p))).trans h' using 1
    ring

#print axioms wrap_bound_at

end ThreeCubesResearch.IX.Wrap
