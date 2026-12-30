import Dec30QCFlagKey

/-! The cubic compatibility identity and recovery from a single scalar divisibility. -/
namespace ThreeCubesResearch.QC

namespace Flag
open EisensteinResidual QuadraticAlgebra

namespace Key
variable (k : Key) {L e x y z n : ℤ}

def J (L e : ℤ) := 3*L^2+3*k.A*L*e+(k.A^2-k.A*k.B+k.B^2)*e^2

theorem pair_square (L e : ℤ) :
    (k.Y L e)^2-k.Y L e*k.Z L e+(k.Z L e)^2 =
    k.T * (k.q.norm*k.T^2+k.M*k.J L e-(2*L+k.A*e)*k.H+(L+k.B*e)*k.D) := by
  unfold Y Z J
  linear_combination k.norm_UV+
    (3*L^2+3*k.A*L*e+(k.A^2-k.A*k.B+k.B^2)*e^2)*k.norm_RS-
    (2*L+k.A*e)*k.bilinear.1+(L+k.B*e)*k.bilinear.2

theorem cubic (ht : k.T ≠ 0) (h : 3*k.B*L= -k.H)
    (hy : k.Y L e=k.T^2*y) (hz : k.Z L e=k.T^2*z) (he : e=y+z) :
    k.level L e=(L+k.A*e)^3+k.T^3*(y^3+z^3) := by
  have k₁ := k.pair_square L e
  rw [hy,hz] at k₁
  have k₂ : k.T^3*(y^2-y*z+z^2) =
      k.q.norm*k.T^2+k.M*k.J L e-(2*L+k.A*e)*k.H+(L+k.B*e)*k.D := by
    apply mul_left_cancel₀ ht
    linear_combination k₁
  have k₃ : y^3+z^3=e*(y^2-y*z+z^2) := by rw [he]; ring
  rw [k₃]
  unfold level A
  unfold J A at k₂
  linear_combination -e*k₂-e*(k.B*e-L+k.M*e)*h

theorem recover (ht : k.T ≠ 0) (h : 3*k.B*L= -k.H)
    (hp : k.P*e=k.U+k.V-3*k.S*L) (hd : k.T^2 ∣ k.Y L e)
    (hn : k.T^3*n=k.level L e) :
    ∃ x y z : ℤ, x^3+y^3+z^3=n ∧
      e=y+z ∧ k.T*x=L+k.A*e ∧ k.T^2*y=k.Y L e := by
  obtain ⟨y,hy⟩ := hd
  have hz : k.Z L e=k.T^2*(e-y) := by
    linear_combination k.balance L e - hy - hp
  have he : e=y+(e-y) := by ring
  have hc := k.cubic ht h hy hz he
  have eq : (L+k.A*e)^3=k.T^3*(n-y^3-(e-y)^3) := by linear_combination -hn-hc
  obtain ⟨x,hx⟩ := (Int.pow_dvd_pow_iff (by decide : 3≠0)).mp ⟨_,eq⟩
  refine ⟨x,y,e-y,?_,he,hx.symm,hy.symm⟩
  rw [hx] at eq
  apply mul_left_cancel₀ (pow_ne_zero 3 ht)
  linear_combination eq

end Key

#print axioms Key.pair_square
#print axioms Key.cubic
#print axioms Key.recover

end Flag

end ThreeCubesResearch.QC
