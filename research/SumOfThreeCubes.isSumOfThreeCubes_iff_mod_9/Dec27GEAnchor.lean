import Dec27GECyclicGap

/-! Tangent triangle and translation of the order-nine family.
The denominators cancel in the sum condition. -/

namespace ThreeCubesResearch.Dec27GE.Gap
open Dec26GU

def anchor (u v : ℤ) : ℤ := -u^3-2*u^2*v-u*v^2-v^3
def first (u v : ℤ) : ℤ := anchor u v + 2 * shape u v * (u+v)
def middle (u v : ℤ) : ℤ := anchor u v + 2 * shape u v * v
def total (u v : ℤ) : ℤ := -u^3+3*u*v^2+v^3

theorem anchor_pairs (u v : ℤ) :
    first u v + middle u v = 2*v*(u+v)^2 ∧
    middle u v + anchor u v = -2*u^2*(u+v) ∧
    anchor u v + first u v = 2*u*v^2 ∧
    first u v + middle u v + anchor u v = total u v := by
  unfold first middle total anchor shape
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem anchor_norm (u v : ℤ) :
    total u v ^ 2 + 3*total u v*prod u v+9*prod u v^2=shape u v^3 ∧
    2*total u v+3*prod u v = -discRoot u v := by
  unfold total prod shape discRoot
  constructor <;> ring

theorem anchor_tangent (u v : ℤ) :
    first u v^2*middle u v+middle u v^2*anchor u v+anchor u v^2*first u v =
      total u v^3-24*prod u v^3 ∧
    first u v^3+middle u v^3+anchor u v^3=total u v^3-24*prod u v^3 := by
  unfold first middle total anchor prod shape
  constructor <;> ring

theorem anchor_translate (u v k t : ℤ) :
    (k*first u v+t)^3+(k*middle u v+t)^3+(k*anchor u v+t)^3 =
      (k*total u v+t)*((k*total u v)^2+3*t^2)-24*(k*prod u v)^3+
        k^2*t*(2*shape u v)^3 := by
  unfold first middle total anchor prod shape
  ring

theorem nine_denominator {M L g k t n : ℤ} (nz : M ≠ 0)
    (norm : L^2+3*L*g+9*g^2=M^3)
    (h : (k*L+t)*((k*L)^2+3*t^2)-24*(k*g)^3+k^2*t*(2*M)^3=n*(2*M)^3) :
    ∃ s : ℤ, k*L+3*t=2*M*s ∧ 9*n=s^3+6*s*k^2*M-k^3*(2*L+3*g) := by
  have e : (k*L+3*t)^3=(2*M)^3*(9*n-k^2*(k*L+9*t-3*k*g)) := by
    linear_combination 9*h - 8*k^3*(L-3*g)*norm
  obtain ⟨s,hs⟩ := (Int.pow_dvd_pow_iff (a:=2*M) (b:=k*L+3*t) (by decide : 3≠0)).mp
    ⟨_,e⟩
  rw [hs,mul_pow] at e
  have eq := mul_left_cancel₀ (show (2*M)^3 ≠ 0 by exact pow_ne_zero _ (mul_ne_zero (by decide) nz)) e
  exact ⟨s,hs,by linear_combination -eq + 3*k^2*hs⟩

theorem nine_integral {u v k t n : ℤ}
    (nz : shape u v ≠ 0)
    (h : (k*first u v+t)^3+(k*middle u v+t)^3+(k*anchor u v+t)^3=
      n*(2*shape u v)^3) :
    ∃ x : ℤ, k*middle u v+t=2*shape u v*x ∧ x^3+(x-k*v)^3+(x+k*u)^3=n := by
  rw [anchor_translate] at h
  obtain ⟨s,hs,hq⟩ := nine_denominator nz (anchor_norm u v).1 h
  rw [(anchor_norm u v).2] at hq
  have div : (3:ℤ) ∣ s-k*(u-v) := by
    apply Int.prime_three.dvd_of_dvd_pow (n:=3)
    refine ⟨3*n-2*s*k^2*shape u v-k^3*(u-v)*shape u v-s*k*(u-v)*(s-k*(u-v)),?_⟩
    unfold shape discRoot at *
    linear_combination -hq
  obtain ⟨x,hx⟩ := div
  refine ⟨x,?_,?_⟩
  · have e : 3*(k*middle u v+t-2*shape u v*x)=0 := by
      unfold middle anchor shape total at *
      linear_combination hs + 2*(u^2+u*v+v^2)*hx
    omega
  · have e := translate x k u v
    rw [show 3*x+k*(u-v)=s by omega] at e
    linarith

#print axioms anchor_pairs
#print axioms anchor_tangent
#print axioms nine_denominator
#print axioms nine_integral

end ThreeCubesResearch.Dec27GE.Gap
