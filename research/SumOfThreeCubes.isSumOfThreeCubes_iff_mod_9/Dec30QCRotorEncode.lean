import Dec30QCRotorPick

/-! The cubic row yields the two bounded integer quantities required by the phase argument. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


open Stride DyadicCount FX.Mesh RootBarrier
variable {n D C : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {J B Y r p q : ℕ}


variable {L d : ℤ}

omit ρ in
theorem plane_down (hY : 0 < Y) (hr : 0 < r)
    (a : |(Y:ℤ)^2*r^2*d|^3 ≤ C*((Y:ℤ)^2*r)^4) :
    |d|^3 * (r:ℤ)^2 ≤ C * (Y:ℤ)^2 := by
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Y:ℤ)^2*r^2)] at a
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Y:ℤ)^6*r^4)
  linear_combination a

omit ρ in
theorem cost_down (hr : 0 < r)
    (a : |(r:ℤ)*L|^3 ≤ C*(Y:ℤ)^3*((Y:ℤ)^2*r)^4) :
    |L|^3 ≤ C * r * (Y:ℤ)^11 := by
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] at a
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (r:ℤ)^3)
  linear_combination a

variable {Q : ℕ} {t x y : ℤ}

theorem Pick.input (h : Pick A U (Y^2) t x y) (a : Anchor n D A U (Y^2) F)
    (f : Row n F) (cp : ∀ i, MeshSharp.AtPrime F (P.p i) D A)
    (fr : Free P (Y^4)) (b : Budget F D A Q C J) (hj : J < Y^2)
    (hx : |x| ≤ (Q:ℤ)*Y) (hy : |y| ≤ (Q:ℤ)*Y) :
    Input P C Y (Cost D A x y U) ((Y:ℤ)^2*t*U 0^2) := by
  intro v
  let r := P.prod v
  let q := Y^2*r
  have pr : 0 < r := P.prod_pos v
  have py : 0 < Y := Nat.pos_of_ne_zero (by intro e; simp [e] at hj)
  have jq : J < q := hj.trans_le (Nat.le_mul_of_pos_right _ pr)
  have pq : 0 < q := Nat.zero_lt_of_lt jq
  have near : ∀ i, ((Y^2:ℕ):ℤ) ∣ F q i-U i :=
    fun i => by simpa using dvd_sub (f.compatible _ _ (by positivity) pq
      (dvd_mul_right _ _) i) (a.near i)
  have center : ∀ i, (r:ℤ) ∣ A i-D*F q i :=
    aligned f cp pq (v:=v) (dvd_mul_left _ _)
  have e : cube A = n*D^3 := MeshSharp.cube_of_anchor (cp 0) (see f) (P.prime 0)
  have cop : IsCoprime ((Y^2:ℕ):ℤ) ((r:ℤ)^2) :=
    (Nat.Coprime.of_dvd_left (pow_dvd_pow Y (by decide : 2 ≤ 4)) (fr.prod v)).isCoprime.pow_right
  have by' : ((Y^2:ℕ):ℤ) ∣ Plane D A (F q) := by
    simpa only [Plane,a.plane,mul_zero,sub_zero] using plane_diff near D A
  have br := contact f pq e (dvd_mul_left r (Y^2)) center
  obtain ⟨d,hd⟩ := cop.mul_dvd by' br
  obtain ⟨L,hL⟩ : (r:ℤ) ∣ Cost D A x y (F q) :=
    dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right (center 1) _)
      (dvd_mul_of_dvd_right (center 2) _)) _
  refine ⟨L,d,?_,?_,?_⟩
  · have shift := h.shift a near ((see f).value_down pq (dvd_mul_right _ _))
    rw [hL,hd,Nat.cast_pow,← pow_mul] at shift
    convert shift using 1
    unfold r
    ring
  · apply cost_down (r:=r) pr
    have co := b.cost q jq Y x y hx hy
    rw [hL] at co
    simpa only [q,Nat.cast_mul,Nat.cast_pow] using co
  · apply plane_down (r:=r) py pr
    have pl := b.plane q jq
    rw [hd] at pl
    simpa only [q,Nat.cast_mul,Nat.cast_pow] using pl

#print axioms Pick.input

end
end Rotor

end ThreeCubesResearch.QC
