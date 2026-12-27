import Dec26GUConeCyclic
import Mathlib.RingTheory.Coprime.Lemmas

/-! A fixed-level integral conic family and the exact lift to matrices. -/
namespace ThreeCubesResearch.GUCone
open Dec26GCMatrix Matrix

structure Row {K : Type*} [CommRing K] (n q z r v : K) : Prop where
  first : q*r=z^3+n+3
  second : 3*v=r^2+3*r*z-q

variable {n q z r v H g a t m : ℤ}

theorem Row.point (o : Row n q z r v) :
    Point n (Norm (z+r) z v) (z+r) z
      (Norm (z+r) z v*r+2*v-(z+r)*z) := by
  let g := z+r
  let H := Norm g z v
  let u := 2*v-g*z
  have en : 4*H=u^2+3*g^2*z^2 := by unfold H Norm u;ring
  have ek : 4*n+12+6*r*u=2*(g+z)*(2*g-z)*(g-2*z) := by
    unfold g u
    linear_combination -4*o.first+4*r*o.second
  have e : g-z=r := by unfold g;ring
  change 4*H*n+3*(H*r+2*v-g*z)^2=form H g z
  unfold form
  rw [e,show H*r+2*v-g*z=H*r+u by unfold u;ring]
  linear_combination H*ek-3*en

def Partial (n m : ℤ) : Prop :=
  ∀ B : ℤ, ∃ (t : ℤ) (U : Mat), m^2∣t ∧ B < |t| ∧ test n t U ∧ IsUnit (frame U).det

theorem lift_norm (hH : H=Norm g z v) (hc : IsCoprime H z)
    (ha : H∣a*z+v) : H∣a^2+a*(H+g)+(H+g)^2 := by
  have he : IsCoprime H (z^2) := hc.pow_right
  apply he.dvd_of_dvd_mul_left
  obtain ⟨k,hk⟩ := ha
  refine ⟨1+k*(a*z-v+g*z)+(a+H+2*g)*z^2,?_⟩
  unfold Norm at hH
  linear_combination (a*z-v+g*z)*hk-hH

theorem lift (hH : H=Norm g z v) (hc : IsCoprime H z)
    (hn : H≠0) (o : Point n H g z (H*(g-z)+2*v-g*z))
    (hm : IsCoprime m H) (hg : m∣H+g) (pm : 0<m) : Partial n m := by
  intro B
  obtain ⟨c,d,ec⟩ := hm.symm.mul_right hc
  have hpos : 0<H := by
    have hh : 4*H=(2*v-g*z)^2+3*(g*z)^2 := by unfold Norm at hH;linear_combination 4*hH
    apply lt_of_le_of_ne _ hn.symm
    nlinarith [sq_nonneg (2*v-g*z),sq_nonneg (g*z)]
  let L := |d*m*v|+H*(|B|+1)+|H+g|+1
  let a := -d*m*v+H*m*L
  let i := c*v+m*z*L
  have e : a*z+v=H*i := by unfold a i;linear_combination -v*ec
  obtain ⟨t,et⟩ := lift_norm hH hc ⟨i,e⟩
  let b := 2*(H+g)-H+a-t+i
  refine ⟨t,mat H (H+g) z a b t,?_,?_,matrix_of_point hn ?_ et.symm,?_⟩
  · have cp : IsCoprime (m^2) H := hm.pow_left
    apply cp.dvd_of_dvd_mul_left
    rw [←et]
    obtain ⟨j,hj⟩ := hg
    have ea : a=m*(-d*v+H*L) := by unfold a;ring
    rw [ea,hj]
    exact ⟨(-d*v+H*L)^2+(-d*v+H*L)*j+j^2,by ring⟩
  · have p : 0<H*(|B|+1) := mul_pos hpos (by have := abs_nonneg B;omega)
    have hL : 0<L := by unfold L;have := abs_nonneg (d*m*v);have := abs_nonneg (H+g);omega
    have ha : H*(|B|+1)+|H+g|+1≤a := by
      have hh : 1≤H*m := mul_pos hpos pm
      have hl := mul_le_mul_of_nonneg_right hh hL.le
      rw [one_mul] at hl
      unfold a
      have u := le_abs_self (d*m*v)
      have vL : L=|d*m*v|+H*(|B|+1)+|H+g|+1 := rfl
      linarith only [u,vL,hl]
    have h₁ : H*|B|<a := by rw [mul_add,mul_one] at ha;have := abs_nonneg (H+g);omega
    have h₂ : 1≤a+(H+g) := by have := neg_le_abs (H+g);omega
    have h₃ : a≤H*t := by
      have ha' : 0≤a := by have := abs_nonneg (H+g);omega
      nlinarith [mul_le_mul_of_nonneg_left h₂ ha',sq_nonneg (H+g)]
    have h₄ := lt_of_mul_lt_mul_left (h₁.trans_le h₃) hpos.le
    exact (le_abs_self B).trans_lt (h₄.trans_le (le_abs_self t))
  · have ed : mark H (H+g) z a b t=H*(g-z)+2*v-g*z := by
      unfold mark b
      linear_combination -2*e
    rw [ed,add_sub_cancel_left]
    exact o
  have hd : data H (H+g) z a b t=v := by unfold data b;linear_combination -e
  rw [primitive hn et.symm hd (by rw [add_sub_cancel_left];exact hH)]
  exact isUnit_one.neg

theorem Row.matrix (o : Row n q z r v)
    (hc : IsCoprime (Norm (z+r) z v) z)
    (hn : Norm (z+r) z v≠0)
    (hm : IsCoprime m (Norm (z+r) z v))
    (hg : m∣Norm (z+r) z v+(z+r)) (pm : 0<m) : Partial n m := by
  apply lift rfl hc hn _ hm hg pm
  rw [add_sub_cancel_left]
  exact o.point

#print axioms Row.point
#print axioms lift
#print axioms Row.matrix
end ThreeCubesResearch.GUCone
