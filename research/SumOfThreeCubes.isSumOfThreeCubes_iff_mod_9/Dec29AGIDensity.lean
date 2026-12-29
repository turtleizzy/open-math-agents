import PositiveRoundedRichmond

/-! Two simultaneous local cancellations in Richmond's positive rational parametrization. -/
namespace ThreeCubesResearch.AGI.Density
open ThreeCubesResearch.PositiveRoundedRichmond

variable {K : Type*} [CommRing K]

def J (v w : K) := v^3+24*v*w^2-16*w^3
def L (v w : K) := v^3+6*v^2*w-24*v*w^2+8*w^3
def M (n v w : K) := (n+J v w)^2-72*n*(v-w)*w^2
def T (n v w : K) := (n+J v w)^3-108*n*w^2*(v*(n+J v w)-w*J v w)
def X (n v w : K) := 972*n*v^3*w^3+T n v w
def Y (n v w : K) := 972*n*v^3*w^3-T n v w
def Z (n v w : K) := 108*n*v*w^2*(n+L v w)
def C (n v w : K) := 18*v*w*M n v w

theorem match_richmond (n v w : K) :
    let a := -3*v
    let g := 2*(w-v)
    let c := 3*g-2*a
    let b := 3*n-6*g^3+6*a*g^2-a^3
    c = 6*w ∧ b = 3*(n+J v w) ∧ H n g c b = 9*M n v w ∧
    D n g c a b = -27*C n v w ∧
    U n g c a b - V n g c b = -27*Y n v w ∧
    V n g c b + W n c a - U n g c a b = -27*X n v w ∧
    U n g c a b - W n c a = -27*Z n v w := by
  dsimp [U,V,W,D,H,C,M,X,Y,Z,T,L,J]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem identity (n v w : ℤ) :
    X n v w ^ 3 + Y n v w ^ 3 + Z n v w ^ 3 = n * C n v w ^ 3 := by
  have h := PositiveRoundedRichmond.identity n (2*(w-v)) (-3*v)
  obtain ⟨_,_,_,eD,eY,eX,eZ⟩ := match_richmond n v w
  dsimp only at h
  rw [eD,eX,eY,eZ] at h
  apply mul_left_cancel₀ (show (-27:ℤ)^3 ≠ 0 by norm_num)
  linear_combination h

theorem d_expansion (n v w : K) :
    M n v w = (n+8*w^3)*(n+32*w^3) +
      v*(2*n*v^2-24*n*w^2+v^5+48*v^3*w^2-32*v^2*w^3+576*v*w^4-768*w^5) ∧
    T n v w = (n+8*w^3)*(n+8*w^3-36*v*w^2)*(n-64*w^3) +
      v^2*(3*n^2*v+3*n*v^4+36*n*v^2*w^2+12*n*v*w^3-864*n*w^4+v^7+
      72*v^5*w^2-48*v^4*w^3+1728*v^3*w^4-2304*v^2*w^5+14592*v*w^6-27648*w^7) := by
  unfold M T J
  constructor <;> ring

theorem cancel_d {n v w d : ℤ} (hv : d ∣ v) (hn : d ∣ n+8*w^3) :
    d^2 ∣ C n v w ∧ d^2 ∣ Z n v w ∧ d^2 ∣ X n v w ∧ d^2 ∣ Y n v w := by
  obtain ⟨eM,eT⟩ := d_expansion n v w
  have hm : d ∣ M n v w := by
    rw [eM]
    exact dvd_add (dvd_mul_of_dvd_left hn _) (dvd_mul_of_dvd_left hv _)
  have ht : d^2 ∣ T n v w := by
    rw [eT]
    have hx : d ∣ n+8*w^3-36*v*w^2 :=
      dvd_sub hn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv _) _)
    rw [sq d]
    exact dvd_add (dvd_mul_of_dvd_left (mul_dvd_mul hn hx) _)
      (dvd_mul_of_dvd_left (by rw [sq]; exact mul_dvd_mul hv hv) _)
  have hl : d ∣ n+L v w := by
    rw [show n+L v w = n+8*w^3+v*(v^2+6*v*w-24*w^2) by unfold L; ring]
    exact dvd_add hn (dvd_mul_of_dvd_left hv _)
  have hu : d^2 ∣ 972*n*v^3*w^3 := by
    rw [show 972*n*v^3*w^3 = v^2*(972*n*v*w^3) by ring]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hv 2) _
  refine ⟨?_,?_,dvd_add hu ht,dvd_sub hu ht⟩
  · rw [sq d]
    exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv _) _) hm
  · rw [sq d]
    exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv _) _) hl

theorem cancel_w {n v w : ℤ} (hn : w ∣ n+v^3) :
    w^3 ∣ C n v w ∧ w^3 ∣ Z n v w ∧ w^3 ∣ X n v w ∧ w^3 ∣ Y n v w := by
  have hj : w ∣ n+J v w := by
    rw [show n+J v w = n+v^3+w*(24*v*w-16*w^2) by unfold J; ring]
    exact dvd_add hn (dvd_mul_right _ _)
  have hl : w ∣ n+L v w := by
    rw [show n+L v w = n+v^3+w*(6*v^2-24*v*w+8*w^2) by unfold L; ring]
    exact dvd_add hn (dvd_mul_right _ _)
  have hm : w^2 ∣ M n v w := dvd_sub (pow_dvd_pow_of_dvd hj 2) (dvd_mul_left _ _)
  have ht : w^3 ∣ T n v w := by
    refine dvd_sub (pow_dvd_pow_of_dvd hj 3) ?_
    rw [pow_succ w 2]
    exact mul_dvd_mul (dvd_mul_left _ _)
      (dvd_sub (dvd_mul_of_dvd_right hj _) (dvd_mul_right _ _))
  have hu : w^3 ∣ 972*n*v^3*w^3 := dvd_mul_left _ _
  refine ⟨?_,?_,dvd_add hu ht,dvd_sub hu ht⟩
  · rw [pow_succ' w 2]
    exact mul_dvd_mul (dvd_mul_left _ _) hm
  · rw [pow_succ w 2]
    exact mul_dvd_mul (dvd_mul_left _ _) hl

/-- A simultaneous factor of the common denominator and three cubic numerators. -/
theorem cancel {n v w d : ℤ} (hv : d ∣ v) (hn : d ∣ n+8*w^3)
    (hw : w ∣ n+v^3) (hc : IsCoprime d w) :
    d^2*w^3 ∣ C n v w ∧ d^2*w^3 ∣ Z n v w ∧
    d^2*w^3 ∣ X n v w ∧ d^2*w^3 ∣ Y n v w := by
  have h : IsCoprime (d^2) (w^3) := hc.pow
  obtain ⟨a,b,c,e⟩ := cancel_d hv hn
  obtain ⟨f,g,i,j⟩ := cancel_w hw
  exact ⟨h.mul_dvd a f, h.mul_dvd b g, h.mul_dvd c i, h.mul_dvd e j⟩

#print axioms match_richmond
#print axioms identity
#print axioms d_expansion
#print axioms cancel_d
#print axioms cancel_w
#print axioms cancel
end ThreeCubesResearch.AGI.Density
