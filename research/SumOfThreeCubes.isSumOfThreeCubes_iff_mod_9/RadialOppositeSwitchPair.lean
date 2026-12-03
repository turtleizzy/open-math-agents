import RadialIntegralPrimeDeletion
import Mathlib.Tactic.NormNum.Prime
import InteriorPrimeLucas

namespace ThreeCubesResearch.RadialOppositeSwitchPair

/-- Clearing a prime denominator on a plane whose slope can itself have denominators. -/
theorem terminal {p c i j n A B C : ℤ} (hp : Prime p) (ho : Odd p)
    (hc : c ≠ 0) (hpi : IsCoprime p i) (hci : IsCoprime c i)
    (shape : p^6*c^3+4*i^3=c^3+4*j^3)
    (plane : p^2*c*C=i*(A+B)) (level : A^3+B^3+C^3=n*p^3) :
    ∃ x y h : ℤ, x^3+y^3+(j*h)^3=n ∧ x+y=c*h ∧
      A+B=p^3*c*h ∧ A-B=x-y ∧ C=p*i*h := by
  obtain ⟨r,hr⟩ : p ∣ A+B :=
    hpi.dvd_of_dvd_mul_left ⟨p*c*C, by rw [←plane]; ring⟩
  have hcube : p ∣ C^3 := by
    refine ⟨n*p^2-r*(A^2-A*B+B^2),?_⟩
    linear_combination level-(A^2-A*B+B^2)*hr
  obtain ⟨g,hg⟩ := hp.dvd_of_dvd_pow hcube
  obtain ⟨h,hh⟩ : p^3*c ∣ A+B :=
    ((show IsCoprime (p^3) i from hpi.pow_left).mul_left hci).dvd_of_dvd_mul_left
      ⟨g, by rw [←plane,hg]; ring⟩
  have hC : C=p*i*h := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hc)
    rw [plane,hh]; ring
  obtain ⟨k,hk⟩ := (show Odd (p^3) from ho.pow)
  let x:=A-k*c*h
  let y:=B-k*c*h
  have hout : x+y=c*h := by dsimp [x,y]; linear_combination hh+c*h*hk
  have hw : A-B=x-y := by dsimp [x,y]; ring
  refine ⟨x,y,h,?_,hout,hh,hw,hC⟩
  have eq : 4*(A^3+B^3+C^3) = 4*p^3*(x^3+y^3+(j*h)^3) := by
    calc
      4*(A^3+B^3+C^3)=(A+B)^3+3*(A+B)*(A-B)^2+4*C^3 := by ring
      _ = (p^3*c*h)^3+3*(p^3*c*h)*(x-y)^2+4*(p*i*h)^3 := by rw [hh,hw,hC]
      _ = p^3*((c*h)^3+3*(c*h)*(x-y)^2+4*(j*h)^3) := by
        linear_combination p^3*h^3*shape
      _ = 4*p^3*(x^3+y^3+(j*h)^3) := by rw [←hout]; ring
  rw [level] at eq
  apply mul_left_cancel₀ (pow_ne_zero 3 hp.ne_zero)
  linarith

def coeff (j c : ℤ) : ℤ := -432*(c^3+4*j^3)*c^3

theorem shape_rows :
    (17:ℤ)^6*52^3+4*(-1293)^3=52^3+4*9459^3 ∧
    (37:ℤ)^6*26^3+4*(-22803)^3=26^3+4*(-8355)^3 := by decide

theorem coefficients :
    coeff 9459 52 = -(2^12*3^3*13^3*31*919*29706979) ∧
    coeff (-8355) 26 = 2^9*3^3*13^3*229*2546852989 := by decide

private theorem p6846379 : Nat.Prime 6846379 := by
  apply InteriorPrimeLucas.certify 6846379 10 24 [2, 3, 7, 7, 11, 29, 73] (by decide) (by decide) ?_ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem p29706979 : Nat.Prime 29706979 := by
  apply InteriorPrimeLucas.certify 29706979 3 26 [2, 3, 7, 701, 1009] (by decide) (by decide) ?_ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem p2546852989 : Nat.Prime 2546852989 := by
  apply InteriorPrimeLucas.certify 2546852989 6 33 [2, 2, 3, 31, 6846379] (by decide) (by decide) ?_ (by decide) (by decide)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact p6846379 | norm_num

theorem prime_support :
    ∀ p ∈ ([13,31,919,29706979,229,2546852989] : List ℕ), Nat.Prime p ∧ p%3=1 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor
  all_goals first | exact p29706979 | exact p2546852989 | norm_num

theorem local_units :
    (coeff 9459 52/2^12)%4=3 ∧ (coeff (-8355) 26/2^9)%4=3 ∧
    (coeff 9459 52/3^3)%9=2 ∧ (coeff (-8355) 26/3^3)%9=2 ∧
    (13^3*31*919*29706979:ℕ)%4=3 ∧ (13^3*229*2546852989:ℕ)%4=1 := by decide

end ThreeCubesResearch.RadialOppositeSwitchPair
#print axioms ThreeCubesResearch.RadialOppositeSwitchPair.terminal
#print axioms ThreeCubesResearch.RadialOppositeSwitchPair.shape_rows
#print axioms ThreeCubesResearch.RadialOppositeSwitchPair.coefficients
#print axioms ThreeCubesResearch.RadialOppositeSwitchPair.prime_support
#print axioms ThreeCubesResearch.RadialOppositeSwitchPair.local_units
