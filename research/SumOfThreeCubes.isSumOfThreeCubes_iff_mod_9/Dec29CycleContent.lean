import Dec29CycleShape
import Dec26AdjFactor

/-! A common divisor of one input forces divisibility of two output squares. -/
namespace ThreeCubesResearch.CycleGrid

open CubicPath EisensteinResidual FixedGrid NormGrid QuadraticAlgebra

set_option maxHeartbeats 2000000 in
theorem imag (n : ℤ) (X Y Z : Vec ℤ) :
    (col n X Y Z).im=3*((cycle n X Z Y).r-(cycle n X Y Z).r) := by
  simp only [col,cycle,plus,mul,N,mode,adj,pow_succ,pow_zero,
    re_mul,im_mul,im_add,im_sub,re_one,im_one,re_intCast,im_intCast,
    re_ofNat,im_ofNat,Int.cast_id]
  ring

theorem cyclic (n : ℤ) (X Y Z : Vec ℤ) :
    cycle n Y Z X=cycle n X Y Z := by
  apply Vec.ext <;> simp only [cycle,plus] <;> ring

theorem back (n : ℤ) (X Y Z : Vec ℤ) :
    cycle n Y X Z=cycle n X Z Y := by
  rw [←cyclic n Y X Z]

section
variable {R : Type*} [CommRing R]

theorem adj_link (n : R) (A B : Vec R) :
    adj n (mul n (adj n A) B)=sc (N n A) (mul n (adj n B) A) := by
  rw [Factors.adj_mul,adj_twice,mul_sc,NormGrid.mul_comm n A]

theorem annihilate (n : R) (A B : Vec R)
    (f : (mul n (adj n A) B).r=0) (g : (mul n (adj n B) A).t=0) :
    (mul n (adj n A) B).s^2=0 ∧ (mul n (adj n B) A).r^2=0 := by
  have p := congrArg Vec.t (adj_link n A B)
  have q := congrArg Vec.r (adj_link n B A)
  simp only [adj,sc] at f g p q
  simp only [f,g,zero_mul,mul_zero,sub_zero] at p q
  exact ⟨p,q⟩

end

variable {n : ℤ} {X Y Z : Vec ℤ} {p : ℕ}

theorem reduce_cycle (h : (p:ℤ)∣X.r) (i : (p:ℤ)∣X.s) (j : (p:ℤ)∣X.t) (n : ℤ)
    (Y Z : Vec ℤ) :
    vmap (Int.castRingHom (ZMod p)) (cycle n X Y Z)=
    mul (n:ZMod p) (adj n (vmap (Int.castRingHom (ZMod p)) Y))
      (vmap (Int.castRingHom (ZMod p)) Z) := by
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd] at h i j
  apply Vec.ext <;>
    simp [cycle,vmap,mul,adj,plus,h,i,j]

/-- The same bound applies to the other two inputs by cyclic permutation. -/
theorem common (h : (p:ℤ)∣X.r) (i : (p:ℤ)∣X.s) (j : (p:ℤ)∣X.t)
    (a : (p:ℤ)∣(cycle n X Y Z).r) (b : (p:ℤ)∣(cycle n X Z Y).t) :
    (p:ℤ)∣(cycle n X Y Z).s^2 ∧ (p:ℤ)∣(cycle n X Z Y).r^2 := by
  let f := Int.castRingHom (ZMod p)
  have t := annihilate (n:ZMod p) (vmap f Y) (vmap f Z)
  dsimp only [f] at t
  rw [←reduce_cycle h i j n Y Z,←reduce_cycle h i j n Z Y] at t
  simp only [vmap,Int.coe_castRingHom] at t
  simp only [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_pow] at a b ⊢
  exact t a b

#print axioms imag
#print axioms common

end ThreeCubesResearch.CycleGrid
