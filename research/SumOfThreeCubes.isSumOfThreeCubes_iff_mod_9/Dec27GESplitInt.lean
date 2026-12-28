import Dec27GESplitLift
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-! An exact integer corollary of the degree-seventeen modular lift.
The polynomial evaluations are specified by cleared equations. -/
namespace ThreeCubesResearch.GESplit

section
variable {F : Type*} [CommRing F]

def A (n : F) := 1944*n^2
def L (n h : F) := h^6+27*n^2
def J (n h j : F) := A n^2+12*j*A n*L n h+72*j*(j+6)*L n h^2
def degree17 (n u h T : F) :=
  A n^2*27*n*T= -18*n*u*h*J n h 1-3*u^2*h^3*J n h 3-2*h^5*J n h 5

theorem cleared {n u h T z : F} (hu : IsUnit (6*n*(n-u^3)))
    (hl : L n h ^ 3=0) (ht : degree17 n u h T) (hz : eqn n u z T=0) :
    z^3=n := by
  rw [show (6:F)=2*3 by ring] at hu
  have hp := isUnit_of_mul_isUnit_right hu
  have hu' := isUnit_of_mul_isUnit_left hu
  have hn := isUnit_of_mul_isUnit_right hu'
  have hu'' := isUnit_of_mul_isUnit_left hu'
  have h2 := isUnit_of_mul_isUnit_left hu''
  have h3 := isUnit_of_mul_isUnit_right hu''
  have ha : IsUnit (A n) := by
    rw [show A n=2^3*3^5*n^2 by unfold A; ring]
    exact ((h2.pow 3).mul (h3.pow 5)).mul (hn.pow 2)
  obtain ⟨q,hq⟩ := (show A n∣L n h from ha.dvd)
  have hj (j : F) : J n h j=A n^2*jet q j := by
    unfold J jet
    rw [hq]
    ring
  have hq' : q^3=0 := by
    rw [hq,mul_pow] at hl
    apply (ha.pow 3).mul_left_cancel
    rw [mul_zero,hl]
  have hq'' : h^6=27*n^2*(72*q-1) := by
    unfold A L at hq
    linear_combination hq
  refine cube u hq' hq'' ?_ hz h2 h3 hn hp
  apply (ha.pow 2).mul_left_cancel
  unfold degree17 at ht
  rw [hj,hj,hj] at ht
  linear_combination ht

end

theorem integer {n u h T z : ℤ} {d : ℕ}
    (hc : IsCoprime (d:ℤ) (6*n*(n-u^3))) (hd : (d:ℤ)∣h^6+27*n^2)
    (ht : degree17 n u h T) (hz : 4*(n-u^3)*z+3*T^2+u^4+8*n*u=0) :
    (d:ℤ)^3 ∣ n-z^3 := by
  have hu : IsUnit (6*(n:ZMod (d^3))*(n-u^3)) := by
    obtain ⟨a,b,hb⟩ := hc.pow_left (m:=3)
    apply isUnit_of_dvd_one
    refine ⟨b,?_⟩
    have h' := congrArg (fun x : ℤ => (x:ZMod (d^3))) hb
    have h₀ : (d:ZMod (d^3))^3=0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
    push_cast at h'
    rw [h₀,mul_zero,zero_add] at h'
    rw [mul_comm]
    exact h'.symm
  have hl : L (n:ZMod (d^3)) h ^ 3=0 := by
    have hd' : ((d^3:ℕ):ℤ) ∣ (h^6+27*n^2)^3 := by
      rw [Nat.cast_pow]
      exact pow_dvd_pow_of_dvd hd 3
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hd'
    push_cast at he
    exact he
  have ht' : degree17 (n:ZMod (d^3)) u h T := by
    unfold degree17 J L A at ht ⊢
    have e := congrArg (fun x : ℤ => (x:ZMod (d^3))) ht
    push_cast at e
    linear_combination e
  have hz' : eqn (n:ZMod (d^3)) u z T=0 := by
    have e := congrArg (fun x : ℤ => (x:ZMod (d^3))) hz
    push_cast at e
    exact e
  rw [← Nat.cast_pow]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  push_cast
  rw [cleared hu hl ht' hz',sub_self]

#print axioms cleared
#print axioms integer
end ThreeCubesResearch.GESplit
