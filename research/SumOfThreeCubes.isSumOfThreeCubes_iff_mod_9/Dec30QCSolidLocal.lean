import Dec30QCSolidSeed

/-! Local selection at every prime away from three, including split primes dividing the lattice index. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

def Primitive (x y z : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬((p:ℤ) ∣ x ∧ (p:ℤ) ∣ y ∧ (p:ℤ) ∣ z)

namespace Seed
variable {p : ℕ} {x y z : ℤ}

theorem leading (x e h : ℤ) : Along 4 (trial x e h) (3*x^2*h^2) := by
  have a : Along 1 (fun r => r) 1 := by simpa using Along.line 0 1
  have b := a.scale (3*x^2)
  have c := (a.pow 2).scale (3*x*h)
  have d := (a.pow 3).scale (h^2)
  have f := ((Along.const (e*h)).padded (by decide : 0 < 1)).add b
  have g := ((b.padded (by decide : 1 < 3)).sub (c.padded (by decide : 2 < 3))).add d
  unfold trial
  simpa using f.mul g

theorem zero_trace (hp : p.Prime) (hp3 : p ≠ 3)
    (hm : (p:ℤ) ∣ (beta y z).norm) (ht : (p:ℤ) ∣ Tr (beta y z)) :
    (p:ℤ) ∣ y ∧ (p:ℤ) ∣ z := by
  have h : (p:ℤ) ∣ 3*z^2 := by
    rw [show 3*z^2=4*(beta y z).norm-Tr (beta y z)^2 by
      simp only [norm_formula,Tr,beta]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hm _) (ht.trans (dvd_pow_self _ (by decide)))
  have pz := (prime hp).dvd_of_dvd_pow (((prime hp).dvd_mul.mp h).resolve_left (away hp hp3))
  refine ⟨(prime hp).dvd_of_dvd_pow (n:=2) ?_,pz⟩
  rw [show y^2=(beta y z).norm+(y-z)*z by simp only [norm_formula,beta]; ring]
  exact dvd_add hm (dvd_mul_of_dvd_right pz _)

theorem nonzero_trace (hp : p.Prime) (hp3 : p ≠ 3)
    (hm : (p:ℤ) ∣ (beta y z).norm) (ht : ¬(p:ℤ) ∣ Tr (beta y z)) :
    4 < p ∧ ¬(p:ℤ) ∣ y+z := by
  constructor
  · have hp2 : p ≠ 2 := by
      rintro rfl
      have h : ((beta y z).norm:ZMod 2)=0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hm
      rw [norm_formula] at h
      push_cast at h
      apply ht
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      unfold Tr
      push_cast
      exact (by decide : ∀ a b : ZMod 2, a^2-a*b+b^2=0 → 2*a-b=0) _ _ h
    by_contra! le
    revert hp hp2 hp3
    interval_cases p <;> decide
  · intro he
    have h : (p:ℤ) ∣ 3*y^2 := by
      rw [show 3*y^2=(beta y z).norm+(y+z)*(2*y-z) by simp only [norm_formula,beta]; ring]
      exact dvd_add hm (dvd_mul_of_dvd_left he _)
    have py := (prime hp).dvd_of_dvd_pow (((prime hp).dvd_mul.mp h).resolve_left (away hp hp3))
    have pz : (p:ℤ) ∣ z := by simpa using dvd_sub he py
    exact ht (dvd_sub (dvd_mul_of_dvd_right py _) pz)

theorem good (hp : p.Prime) (hp3 : p ≠ 3) (h : Primitive x y z)
    (hm : (p:ℤ) ∣ (beta y z).norm) :
    ∃ r : ℤ, ¬(p:ℤ) ∣ trial x (y+z) (Tr (beta y z)) r := by
  have a := prime hp
  by_cases ht : (p:ℤ) ∣ Tr (beta y z)
  · have hx : ¬(p:ℤ) ∣ x := fun e => h p hp ⟨e,zero_trace hp hp3 hm ht⟩
    have hu : ¬(p:ℤ) ∣ 3*x^2 :=
      fun e => hx (a.dvd_of_dvd_pow ((a.dvd_mul.mp e).resolve_left (away hp hp3)))
    refine ⟨1,?_⟩
    simp only [trial,one_pow,mul_one]
    intro e
    rcases a.dvd_mul.mp e with f|f
    · exact hu (by simpa using dvd_sub f (dvd_mul_of_dvd_right ht (y+z)))
    · have g := dvd_add (dvd_sub f (ht.trans (dvd_pow_self _ (by decide : 2 ≠ 0))))
        (dvd_mul_of_dvd_right ht (3*x))
      exact hu (by simpa using g)
  obtain ⟨hp4,he⟩ := nonzero_trace hp hp3 hm ht
  by_cases hx : (p:ℤ) ∣ x
  · refine ⟨1,?_⟩
    have b := dvd_mul_of_dvd_right (hx.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) (3:ℤ)
    simp only [trial,one_pow,mul_one]
    intro e
    rcases a.dvd_mul.mp e with f|f
    · exact ht ((a.dvd_mul.mp (by simpa using dvd_sub f b :
        (p:ℤ) ∣ (y+z)*Tr (beta y z))).resolve_left he)
    · have g := dvd_sub f (dvd_sub b
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx (3:ℤ)) (Tr (beta y z))))
      exact ht (a.dvd_of_dvd_pow (n:=2) (by simpa using g))
  apply (leading x (y+z) (Tr (beta y z))).unit hp hp4
  intro e
  have f := (a.dvd_mul.mp e).resolve_right (fun u => ht (a.dvd_of_dvd_pow u))
  exact hx (a.dvd_of_dvd_pow ((a.dvd_mul.mp f).resolve_left (away hp hp3)))

end Seed

#print axioms Seed.leading
#print axioms Seed.good

end Flag.Solid

end ThreeCubesResearch.QC
