import Dec26FlexTest

/-! The same test as an integral tangent to a variable Mordell curve. -/
namespace ThreeCubesResearch.Flex

def form (i j v : ℚ) := v^4-6*i*v^2+j*v-3*i^2

def delta (i j : ℚ) := j^2-64*i^3

def lineSection (i j v x : ℚ) := x^3+delta i j-(j+2*v*(x-4*i))^2

/-- Tangency with residual intersection (4i,-j). The polynomial
description includes the singular member of this family. -/
def Half (i j v : ℚ) : Prop :=
  ∃ t : ℚ, ∀ x : ℚ, lineSection i j v x=(x-4*i)*(x-t)^2

theorem section_id (i j v x : ℚ) :
    lineSection i j v x = (x-4*i)*((x-2*(v^2-i))^2-4*form i j v) := by
  unfold lineSection delta form
  ring

theorem half_iff {i j v : ℚ} : Half i j v ↔ form i j v=0 := by
  constructor
  · rintro ⟨t,h⟩
    have e := h (4*i+1)
    have f := h (4*i-1)
    rw [section_id] at e f
    have ht : t=2*(v^2-i) := by linear_combination (e+f)/4
    rw [ht] at e
    linear_combination -e/4
  · intro h
    exact ⟨2*(v^2-i),fun x => by rw [section_id,h]; ring⟩

theorem monic {i j : ℤ} {v : ℚ} (h : form i j v=0) :
    ∃ u : ℤ, v=u ∧ quartic i j u=0 := by
  let p := v.num
  let d : ℤ := v.den
  have hd : (0:ℤ)<d := by unfold d; exact_mod_cast v.den_pos
  have hp : (p:ℚ)/d=v := by simpa [p,d] using v.num_div_den
  have cop : IsCoprime p d :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa [p,d] using v.reduced)
  have eq : (p:ℚ)^4=(d:ℚ)*(6*i*p^2*d-j*p*d^2+3*i^2*d^3) := by
    rw [←hp] at h
    have dn : (d:ℚ)≠0 := by exact_mod_cast hd.ne'
    unfold form at h
    field_simp at h
    linear_combination h
  have dv : d∣p^4 := ⟨6*i*p^2*d-j*p*d^2+3*i^2*d^3,by exact_mod_cast eq⟩
  have dd := Int.isUnit_iff.mp (cop.symm.pow_right.isUnit_of_dvd dv)
  have de : d=1 := by omega
  rw [de,Int.cast_one,div_one] at hp
  rw [←hp] at h
  refine ⟨p,hp.symm,?_⟩
  unfold form at h
  unfold quartic
  exact_mod_cast h

theorem rational_half {i j : ℤ} {v : ℚ} :
    Half i j v ↔ ∃ u : ℤ, v=u ∧ quartic i j u=0 := by
  rw [half_iff]
  refine ⟨monic,?_⟩
  rintro ⟨u,rfl,h⟩
  unfold form
  unfold quartic at h
  exact_mod_cast h

theorem double_point (q b : ℤ) :
    let i := q*(b-q^3)
    let j := 3*b^2-4*q^6
    let g := b-2*q^3
    (-3*g^2)^2=(-2*q*g)^3+(j^2-64*i^3) ∧
    3*(-2*q*g)^2=2*(-3*g^2)*(-2*q^2) ∧
    -3*g^2= -j-2*q^2*(-2*q*g-4*i) := by
  dsimp
  constructor
  · ring
  constructor <;> ring

#print axioms half_iff
#print axioms rational_half
#print axioms double_point

end ThreeCubesResearch.Flex
