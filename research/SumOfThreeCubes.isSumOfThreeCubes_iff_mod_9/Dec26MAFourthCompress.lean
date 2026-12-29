import Dec26MAFourth

/-! Compress the fourth point to quadratic coordinates using the three
possible branches at a common pole. -/
namespace ThreeCubesResearch.ReciprocalPlane.FourthPoint
open Compression

def gap (A C R : ℤ) := R-A-C
def pair (A C R : ℤ) := (R+A)*(R+C)
def aux (p c C R : ℤ) := p*c^3-R-C

theorem pair_id (A C R : ℤ) :
    gap A C R*pair A C R=R^3+C^3-(R+C)*J C A := by
  unfold gap pair J
  ring

theorem fourth_id (A C R : ℤ) :
    X A C R=R*J C A-C*pair A C R ∧ Y A C R=A*pair A C R-R*J C A := by
  unfold X Y J pair
  constructor <;> ring

variable {d a c r p q f w A : ℤ}

theorem branches (h : test d r c a p q f w) (he : A=f+p*H a c d) :
    p*J f A=d*q^3 ∧ p*gap A f w*pair A f w=d*q^3*aux p c f w := by
  have hk : p*J f A=d*q^3 := by rw [he]; exact h.2.2.1
  refine ⟨hk,?_⟩
  rw [mul_assoc,pair_id]
  unfold aux
  linear_combination p*h.2.2.2.1-(w+f)*hk

theorem branch_divisor (h : test d r c a p q f w) (hp : IsCoprime p q)
    (he : A=f+p*H a c d) :
    q^3∣J f A ∧ q^3∣gap A f w*pair A f w := by
  obtain ⟨hk,he'⟩ := branches h he
  constructor
  · exact hp.symm.pow_left.dvd_of_dvd_mul_left (hk ▸ dvd_mul_left _ _)
  · apply hp.symm.pow_left.dvd_of_dvd_mul_left
    rw [←mul_assoc,he']
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem quadratic (hd : d≠0) (h : test d r c a p q f w) (he : A=f+p*H a c d) :
    let L := gap A f w
    let B := aux p c f w
    let X₀ := w*L-f*B
    let Y₀ := A*B-w*L
    p*L*X A f w=d*q^3*X₀ ∧ p*L*Y A f w=d*q^3*Y₀ ∧
    X₀^3+Y₀^3=d*H a c d*(p*a*c*L)^3 ∧ X₀+Y₀=p*H a c d*B := by
  intro L B X₀ Y₀
  obtain ⟨hk,hb⟩ := branches h he
  change p*L*pair A f w=d*q^3*B at hb
  have hx : p*L*X A f w=d*q^3*X₀ := by
    rw [(fourth_id A f w).1]
    unfold X₀
    linear_combination L*w*hk-f*hb
  have hy : p*L*Y A f w=d*q^3*Y₀ := by
    rw [(fourth_id A f w).2]
    unfold Y₀
    linear_combination A*hb-L*w*hk
  refine ⟨hx,hy,?_,?_⟩
  · have hg : test d r (1*c) (1*a) p q f w := by simpa using h
    have ht : X A f w^3+Y A f w^3=d*H a c d*(d*a*c*q^3)^3 := by
      rw [he]
      simpa using (from_test hg).2
    apply mul_left_cancel₀ (pow_ne_zero 3 (mul_ne_zero hd (pow_ne_zero 3 h.1)))
    rw [mul_add,←mul_pow,←mul_pow,←hx,←hy,mul_pow (p*L) (X A f w),mul_pow (p*L) (Y A f w),←mul_add,ht]
    ring
  · unfold X₀ Y₀
    linear_combination B*he

theorem split_common (h : test d r c a p q f w) (hp : IsCoprime p q)
    (he : A=f+p*H a c d) {l : ℤ} (hl : l∣q^3) (hm : l∣pair A f w) :
    l∣X A f w ∧ l∣Y A f w := by
  have hj := hl.trans (branch_divisor h hp he).1
  rw [(fourth_id A f w).1,(fourth_id A f w).2]
  exact ⟨dvd_sub (dvd_mul_of_dvd_right hj _) (dvd_mul_of_dvd_right hm _),
    dvd_sub (dvd_mul_of_dvd_right hm _) (dvd_mul_of_dvd_right hj _)⟩

#print axioms branches
#print axioms branch_divisor
#print axioms quadratic
#print axioms split_common
end ThreeCubesResearch.ReciprocalPlane.FourthPoint
