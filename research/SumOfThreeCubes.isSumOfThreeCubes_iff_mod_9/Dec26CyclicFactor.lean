import Dec26CyclicField
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Extract the cube of a polynomial when the residual stays irreducible
after adjoining a primitive cube root of unity. -/
namespace ThreeCubesResearch.CyclicField
open Polynomial

theorem cube_extract {L : Type*} [Field L] {p q r : L[X]}
    (h : IsCoprime p q) (hp : p ≠ 0) (e : p*q=r^3) :
    ∃ t : L[X], t.Monic ∧ p = C p.leadingCoeff * t^3 := by
  obtain ⟨u,s,hu⟩ := exists_associated_pow_of_mul_eq_pow' h e
  obtain ⟨c,_,hc⟩ := Polynomial.isUnit_iff.mp s.isUnit
  rw [←hc] at hu
  have un : u ≠ 0 := by intro uz; apply hp; rw [←hu,uz]; simp
  refine ⟨u*C u.leadingCoeff⁻¹,monic_mul_leadingCoeff_inv un,?_⟩
  have inv : C u.leadingCoeff⁻¹ * C u.leadingCoeff = 1 := by
    rw [←map_mul,inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr un),map_one]
  rw [←hu,leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_C,map_mul,map_pow]
  calc
    _ = u^3*C c*(C u.leadingCoeff⁻¹ * C u.leadingCoeff)^3 := by rw [inv]; ring
    _ = _ := by ring

theorem prime_base {f : ℚ[X]} (h : Irreducible (liftQ f)) : Prime f := by
  refine ⟨fun hf => h.ne_zero (by rw [hf,map_zero]),
    fun hf => h.not_isUnit (hf.map liftQ),?_⟩
  intro a b hd
  have dd : liftQ f ∣ liftQ a * liftQ b := by
    rw [←map_mul]
    exact map_dvd liftQ hd
  exact (h.prime.dvd_mul.mp dd).imp (map_dvd_map' base).mp (map_dvd_map' base).mp

private theorem different {a b : ℚ[X]} (h : IsCoprime a b) {r s : K} (ne : r ≠ s) :
    IsCoprime (liftQ a+C r*liftQ b) (liftQ a+C s*liftQ b) := by
  obtain ⟨u,v,hv⟩ := h.map liftQ
  have inv : C (r-s)⁻¹ * (C r-C s) = 1 := by
    rw [←map_sub,←map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr ne),map_one]
  refine ⟨C (r-s)⁻¹*(v-C s*u), C (r-s)⁻¹*(C r*u-v),?_⟩
  calc
    _ = C (r-s)⁻¹ * (C r-C s) * (u*liftQ a+v*liftQ b) := by ring
    _ = 1 := by rw [inv,hv,one_mul]

theorem coprime_lines {a b : ℚ[X]} (h : IsCoprime a b) :
    IsCoprime (join a b) (join (a-b) (-b)) ∧ IsCoprime (join a b) (liftQ (a+b)) := by
  have conj : join (a-b) (-b)=liftQ a+C (-1-w)*liftQ b := by
    simp only [join,W,map_sub,map_neg,map_one]; ring
  have ne : w ≠ -1-w := by
    intro e
    have he := congrArg QuadraticAlgebra.im e
    norm_num [w,QuadraticAlgebra.im_one] at he
  have ne' : w ≠ 1 := by
    intro e
    have he := congrArg QuadraticAlgebra.im e
    norm_num [w,QuadraticAlgebra.im_one] at he
  rw [conj,map_add]
  exact ⟨different h ne,by simpa only [map_one,one_mul,join,W] using different h ne'⟩

theorem factorization {a b f d : ℚ[X]} (hf : Irreducible (liftQ f))
    (hc : IsCoprime a b) (eq : a^3+b^3=f*d^3) :
    f ∣ a+b ∧ ∃ u v : ℚ[X], (join u v).Monic ∧
      join a b=C (join a b).leadingCoeff*(join u v)^3 := by
  have no (r s : ℚ[X]) (co : IsCoprime r s) : ¬ liftQ f ∣ join r s := by
    intro div
    obtain ⟨hr,hs⟩ := dvd_join div
    exact (prime_base hf).not_isUnit (co.isUnit_of_dvd' hr hs)
  have co : IsCoprime (a-b) (-b) := by
    obtain ⟨m,n,t⟩ := hc
    exact ⟨m,-m-n,by linear_combination t⟩
  have prod : join a b * join (a-b) (-b) * liftQ (a+b)=liftQ f * (liftQ d)^3 := by
    rw [norm_join,←map_mul,←map_pow,←map_mul,←eq]
    congr 1
    ring
  have div : liftQ f ∣ join a b * join (a-b) (-b) * liftQ (a+b) := ⟨_,prod⟩
  have ds := (hf.prime.dvd_mul.mp div).resolve_left (fun dv =>
    ((hf.prime.dvd_mul.mp dv).elim (no _ _ hc) (no _ _ co)))
  have ds' : f ∣ a+b := (map_dvd_map' base).mp ds
  refine ⟨ds',?_⟩
  obtain ⟨q,hq⟩ := ds
  have eq' : join a b * (join (a-b) (-b) * q) = (liftQ d)^3 := by
    apply mul_left_cancel₀ hf.ne_zero
    rw [hq] at prod
    linear_combination prod
  have n : join a b ≠ 0 := by
    intro hz
    exact no _ _ hc (hz ▸ dvd_zero _)
  obtain ⟨cp,cq⟩ := coprime_lines hc
  rw [hq] at cq
  obtain ⟨r,m,t⟩ := cube_extract (cp.mul_right cq.of_mul_right_right) n eq'
  obtain ⟨u,v,rfl⟩ := eq_join r
  exact ⟨u,v,m,t⟩

end ThreeCubesResearch.CyclicField
