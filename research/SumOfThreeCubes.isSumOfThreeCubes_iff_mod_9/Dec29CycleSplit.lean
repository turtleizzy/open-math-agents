import Dec29CycleCriterion
import Dec28EBGridTheorem

/-! An unscaled local lift at three when the level is a unit cube. -/
namespace ThreeCubesResearch.CycleGrid

open CubicPath EisensteinResidual FixedGrid NormGrid QuadraticAlgebra

section
variable {R : Type*} [CommRing R] {n w s a : R}

theorem split_formula (w d s a : R) (j : w*d=1) (u : s=1 ∨ s= -1) :
    N (w^3) ⟨s+a,a*d,a*d^2⟩=s+3*a := by
  unfold N
  rw [show w^3*(a*d)^3=a^3*(w*d)^3 by ring,
      show (w^3)^2*(a*d^2)^3=a^3*(w*d)^6 by ring,
      show 3*w^3*(s+a)*(a*d)*(a*d^2)=3*(s+a)*a^2*(w*d)^3 by ring,j]
  rcases u with rfl|rfl <;> ring

def embed (A : Vec R) : Vec (E R) := ⟨put A.r,put A.s,put A.t⟩

theorem embed_norm (n : R) (A : Vec R) :
    N (put n) (embed A)=put (N n A) := by
  apply QuadraticAlgebra.ext <;> simp only [N,put,embed,pow_succ,pow_zero,
    re_one,im_one,re_mul,im_mul,re_add,im_add,re_sub,im_sub,re_ofNat,im_ofNat] <;> ring

theorem split_three (j : w^3=n) (unit : IsUnit w) (u : s=1 ∨ s= -1)
    (h : w=s+3*a) : Full n 1 := by
  obtain ⟨d,hd⟩ := (show IsUnit w from unit)
  have r : w*(↑d⁻¹:R)=1 := by rw [←hd]; exact d.mul_inv
  let V : Vec R := ⟨s+a,a*↑d⁻¹,a*(↑d⁻¹:R)^2⟩
  have e : N (put n) (embed V)=⟨w,0⟩ := by
    rw [embed_norm,←j,show N (w^3) V=w from (split_formula _ _ _ _ r u).trans h.symm]
    rfl
  apply norm_lifts (z:=0) _ e
  · simp [Q,unit.pow 2]
  simpa using j

end

theorem branch {n : ℤ} {k : ℕ} (hk : k≠0) (j : n%9=1 ∨ n%9=8) :
    Full (n:ZMod (3^k)) 1 := by
  obtain ⟨w,e⟩ := root_three k j
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective w
  have h : ¬3∣b := by
    intro u
    have v := congrArg (reduce (p:=3) hk) e
    have t := (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mpr u
    simp only [map_intCast,map_pow,t,zero_pow (by decide : (3:ℕ)≠0)] at v
    have d : 3∣n := (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mp v.symm
    omega
  have f := unit_cast (p:=3) k (show (b:ZMod 3)≠0 from
    fun g => h ((ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp g))
  rcases (show 3∣b-1 ∨ 3∣b+1 by omega) with ⟨a,g⟩|⟨a,g⟩
  · exact split_three e f (Or.inl rfl) (a:=(a:ZMod (3^k))) (by
      rw [show b=1+3*a by omega];push_cast;rfl)
  exact split_three e f (Or.inr rfl) (a:=(a:ZMod (3^k))) (by
    rw [show b= -1+3*a by omega];push_cast;rfl)

#print axioms split_formula
#print axioms split_three
#print axioms branch

end ThreeCubesResearch.CycleGrid
