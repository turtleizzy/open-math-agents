import Dec30QCSolidFinite

/-! A finite twist, an isotropic column and two nonzero divisors suffice, with no final scalar divisibility. -/
namespace ThreeCubesResearch.QC

namespace Flag.Solid
open EisensteinResidual QuadraticAlgebra FX.Unitary

structure Test (n m : ℤ) (d : Key) (L e : ℤ) : Prop where
  pool : Pool n m d.q
  cop : IsCoprime m d.q.norm
  clean : Clean d.a d.c
  iso : star d.c ∣ beta d.A (d.A-d.B)
  qt : ¬3 ∣ d.q.norm
  ct : ¬3 ∣ d.T
  ma : 3 ∣ d.M
  bb : ¬3 ∣ d.B
  ll : ¬3 ∣ L
  ee : ¬3 ∣ e
  pp : ¬3 ∣ d.P
  ww : ¬3 ∣ d.W
  first : 3*d.B*L= -d.H
  second : d.P*e=d.U+d.V-3*d.S*L
  level : d.T^3*n=d.level L e

theorem iso_iff (d : Key) : (star d.c ∣ beta d.A (d.A-d.B)) ↔
    ∃ b : Eis, star d.a*d.a+star d.c*b+star b*d.c=0 ∧ ofColumn d.q d.a b d.c=d := by
  constructor
  · rintro ⟨b,hb⟩
    have f : b*star d.c=beta d.A (d.A-d.B) := by rw [hb,mul_comm]
    have g : star b*d.c=star (beta d.A (d.A-d.B)) := by rw [←f,star_mul,star_star,mul_comm]
    refine ⟨b,?_,?_⟩
    · rw [←hb,g,mul_comm (star d.a),←NormGrid.norm_eis]
      apply QuadraticAlgebra.ext <;> simp [beta,star_mk,Key.A,Key.M]
      ring
    · unfold ofColumn
      rw [f]
      simp [beta]
  · rintro ⟨b,h,g⟩
    have e := A_value d.q h
    rw [g] at e
    have e' : (b*star d.c).re-(b*star d.c).im=d.B := congrArg Key.B g
    refine ⟨b,?_⟩
    rw [mul_comm]
    apply QuadraticAlgebra.ext
    · exact e
    · change d.A-d.B=_
      omega

namespace Test
variable {n m L e : ℤ} {d : Key} (h : Test n m d L e)
include h

theorem divisors :
    d.H ≠ 0 ∧ d.T^2*d.W ≠ 0 ∧ 3*d.B ∣ d.H ∧ d.P ∣ d.T^2*d.W := by
  have hT : d.T ≠ 0 := by have := h.ct; omega
  have hB : d.B ≠ 0 := by have := h.bb; omega
  have hL : L ≠ 0 := by have := h.ll; omega
  have hW : d.W ≠ 0 := by have := h.ww; omega
  have he : d.H=3*d.B*(-L) := by linear_combination h.first
  exact ⟨by rw [he]; exact mul_ne_zero (mul_ne_zero (by decide) hB) (neg_ne_zero.mpr hL),
    mul_ne_zero (pow_ne_zero 2 hT) hW,⟨_,he⟩,⟨_,(d.second h.first h.second).symm⟩⟩

theorem recovers :
    ∃ x y z : ℤ, x^3+y^3+z^3=n ∧ e=y+z ∧
      d.T*x=L+d.A*e ∧ d.T^2*y=d.Y L e := by
  obtain ⟨b,hb,hg⟩ := (iso_iff d).mp h.iso
  have v : Core n d.q d.a b d.c L e := by
    refine ⟨h.clean,hb,?_,?_,?_,?_⟩ <;> simp only [hg]
    · exact h.ct
    · exact h.first
    · exact h.second
    · exact h.level
  have e := v.recovers
  dsimp only at e
  rw [hg] at e
  exact e

end Test

#print axioms iso_iff
#print axioms Test.divisors
#print axioms Test.recovers

end Flag.Solid

end ThreeCubesResearch.QC
