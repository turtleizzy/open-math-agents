import Dec28GRRay
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-!
Exact cancellation in a fixed direction with total zero.
The common source and target have coprime coordinates
on an explicit two-parameter set.
-/

namespace ThreeCubesResearch.GRZero
open SumOfThreeCubes

variable {u v x z X Z a n b : ℤ}

def lin (u v : ℤ) := u+26*v
def third (u v : ℤ) := u^2-2*u*v-26*v^2
def left (u v : ℤ) := v*lin u v
def right (u v : ℤ) := u*(v-u)
def start (u v : ℤ) := 27*u*v
def finish (u v : ℤ) := (v-u)*lin u v
def level (u v : ℤ) := 3*third u v*left u v*right u v

theorem products (u v : ℤ) :
    start u v+finish u v= -third u v ∧
    left u v+right u v= -third u v ∧
    start u v*finish u v=27*left u v*right u v := by
  unfold start finish left right third lin
  constructor
  · ring
  constructor <;> ring

theorem cubes (u v : ℤ) :
    start u v^3+finish u v^3+third u v^3=27*level u v ∧
    left u v^3+right u v^3+third u v^3=level u v := by
  unfold level start finish left right third lin
  constructor <;> ring

theorem common (u v : ℤ) : GRRay.Common 27 1 (level u v) := by
  obtain ⟨e,f⟩ := cubes u v
  obtain ⟨i,j,_⟩ := products u v
  exact ⟨start u v,finish u v,left u v,right u v,third u v,
    i.trans j.symm,by rw [one_mul];exact e,f⟩

private theorem cop_v (h : IsCoprime u v) : IsCoprime v (third u v) := by
  rw [show third u v=u^2+v*(-2*u-26*v) by unfold third;ring]
  exact h.symm.pow_right.add_mul_left_right _

private theorem cop_u (h : IsCoprime u v) (h₂ : IsCoprime u 26) :
    IsCoprime u (third u v) := by
  rw [show third u v= -(26*v^2)+u*(u-2*v) by unfold third;ring]
  exact (h₂.mul_right h.pow_right).neg_right.add_mul_left_right _

theorem denominator (h : IsCoprime u v) (hb : b∣start u v) (ha : b∣third u v) :
    b∣702 := by
  have hc := ((cop_v h).of_isCoprime_of_dvd_right ha).symm
  have hd := hc.dvd_of_dvd_mul_right hb
  apply (hc.pow_right (n:=2)).dvd_of_dvd_mul_right
  obtain ⟨m,hm⟩ := hd
  obtain ⟨k,hk⟩ := ha
  refine ⟨m*(u-2*v)-27*k,?_⟩
  unfold third at hk
  linear_combination (u-2*v)*hm-27*hk

theorem residue (hu : u ≡ 1 [ZMOD 3]) (hv : v ≡ 2 [ZMOD 3]) :
    level u v ≡ 3 [ZMOD 9] ∧ third u v ≡ 1 [ZMOD 3] := by
  have hl : lin u v ≡ 53 [ZMOD 3] :=
    hu.add ((Int.ModEq.refl 26).mul hv)
  have h₁ : third u v ≡ -107 [ZMOD 3] :=
    ((hu.pow 2).sub (((Int.ModEq.refl 2).mul hu).mul hv)).sub
      ((Int.ModEq.refl 26).mul (hv.pow 2))
  have h₂ : left u v ≡ 106 [ZMOD 3] := hv.mul hl
  have h₃ : right u v ≡ 1 [ZMOD 3] := hu.mul (hv.sub hu)
  have he : third u v*left u v*right u v ≡ 1 [ZMOD 3] :=
    ((h₁.mul h₂).mul h₃).trans (by decide)
  have h : 3*(third u v*left u v*right u v) ≡ 3*1 [ZMOD 3*3] := he.mul_left'
  exact ⟨by unfold level;simpa only [mul_one,mul_assoc,show (3:ℤ)*3=9 by decide] using h,h₁.trans (by decide)⟩

theorem primitive (h : IsCoprime u v) (h₂ : IsCoprime u 26)
    (hu : u ≡ 1 [ZMOD 3]) (hv : v ≡ 2 [ZMOD 3]) :
    IsCoprime (start u v) (finish u v) ∧ IsCoprime (left u v) (right u v) := by
  have h₃ : IsCoprime 3 (third u v) := Int.prime_three.coprime_iff_not_dvd.mpr (by
    have t := Int.modEq_iff_dvd.mp (residue hu hv).2
    omega)
  have h₄ : IsCoprime (start u v) (third u v) :=
    ((show IsCoprime 27 (third u v) from h₃.pow_left (m:=3)).mul_left
      (cop_u h h₂)).mul_left (cop_v h)
  obtain ⟨i,j,k⟩ := products u v
  have h₅ : IsCoprime (finish u v) (third u v) := by
    rw [show finish u v= -start u v+(-1)*third u v by linear_combination i]
    exact h₄.neg_left.add_mul_right_left _
  have h₆ : IsCoprime (left u v) (third u v) :=
    (h₄.mul_left h₅).of_isCoprime_of_dvd_left
      ⟨27*right u v,by linear_combination k⟩
  constructor
  · rw [show finish u v= -third u v+start u v*(-1) by linear_combination i]
    exact h₄.neg_right.add_mul_left_right _
  · rw [show right u v= -third u v+left u v*(-1) by linear_combination j]
    exact h₆.neg_right.add_mul_left_right _

theorem inverse (hs : X+Z+a=0) (ht : x+z+a=0)
    (hX : X^3+Z^3+a^3=27*n) (hx : x^3+z^3+a^3=n) (hn : n≠0) :
    let U := 26*X
    let V := 27*x-X
    let k := 702*V
    k≠0 ∧ start U V=k*X ∧ finish U V=k*Z ∧ left U V=k*x ∧ right U V=k*z ∧
      third U V=k*a := by
  have b : 3*a*x*z=n := by
    linear_combination hx-(x^2+z^2+a^2-x*z-z*a-a*x)*ht
  have c : 3*a*X*Z=27*n := by
    linear_combination hX-(X^2+Z^2+a^2-X*Z-Z*a-a*X)*hs
  have ha : a≠0 := by intro e;apply hn;rw [← b,e];ring
  have h₀ : x≠0 := by intro e;apply hn;rw [← b,e];ring
  have h₁ : X*Z=27*x*z := by
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (3:ℤ)≠0) ha)
    linear_combination c-27*b
  have h₂ : X*(x-X)=z*(27*x-X) := by linear_combination h₁-X*hs+X*ht
  have h₃ : 27*x-X≠0 := by
    intro e
    rw [e,mul_zero] at h₂
    rcases mul_eq_zero.mp h₂ with t|t <;> omega
  dsimp only
  have h₄ : start (26*X) (27*x-X)=702*(27*x-X)*X := by unfold start;ring
  have h₅ : left (26*X) (27*x-X)=702*(27*x-X)*x := by unfold left lin;ring
  have h₆ : right (26*X) (27*x-X)=702*(27*x-X)*z := by
    unfold right
    linear_combination 702*h₂
  obtain ⟨i,j,_⟩ := products (26*X) (27*x-X)
  refine ⟨mul_ne_zero (by decide) h₃,h₄,?_,h₅,h₆,?_⟩
  · linear_combination i-j-h₄+h₅+h₆-702*(27*x-X)*hs+702*(27*x-X)*ht
  · linear_combination j-h₅-h₆-702*(27*x-X)*ht

#print axioms cubes
#print axioms common
#print axioms denominator
#print axioms residue
#print axioms primitive
#print axioms inverse

end ThreeCubesResearch.GRZero
