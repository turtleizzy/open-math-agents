import Dec29CycleRecover

/-! Lifting finite solutions to integer congruences. -/
namespace ThreeCubesResearch.CycleGrid

open CubicPath EisensteinResidual FixedGrid NormGrid QuadraticAlgebra

variable {n m k : ℤ} {A : Vec ℤ} {B : Vec Eis}

/-- Five integer congruences read from a finite solution of the norm system. -/
structure Rows (n k m : ℤ) (A : Vec ℤ) (B : Vec Eis) (x y : ℤ) : Prop where
  linear : m ∣ (mul n A (factor n B)).s-k
  square : m ∣ (mul n A (factor n B)).t
  real : m ∣ (N (n:Eis) B).re-k*x
  imag : m ∣ (N (n:Eis) B).im-k*y
  sum : m ∣ N n A-k*(x+y)

theorem integral_rows {M : ℕ} (h : Soluble (n:ZMod M) (k:ZMod M)) :
    ∃ A B x y, Rows n k M A B x y := by
  obtain ⟨⟨a,b,c⟩,⟨⟨r,s⟩,⟨t,u⟩,⟨v,w⟩⟩,x,y,z,h⟩ := h
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective b
  obtain ⟨c,rfl⟩ := ZMod.intCast_surjective c
  obtain ⟨r,rfl⟩ := ZMod.intCast_surjective r
  obtain ⟨s,rfl⟩ := ZMod.intCast_surjective s
  obtain ⟨t,rfl⟩ := ZMod.intCast_surjective t
  obtain ⟨u,rfl⟩ := ZMod.intCast_surjective u
  obtain ⟨v,rfl⟩ := ZMod.intCast_surjective v
  obtain ⟨w,rfl⟩ := ZMod.intCast_surjective w
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨y,rfl⟩ := ZMod.intCast_surjective y
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective z
  let f := Int.castRingHom (ZMod M)
  let A : Vec ℤ := ⟨a,b,c⟩
  let B : Vec Eis := ⟨⟨r,s⟩,⟨t,u⟩,⟨v,w⟩⟩
  obtain ⟨p,q,g⟩ := images f (n:=n) (m:=k) (A:=A) (B:=B) (x:=x) (y:=y) (z:=z) h
  have cast : put n=(n:Eis) := by apply QuadraticAlgebra.ext <;> simp [put]
  rw [cast] at q
  have lift {i j : ℤ} (d : f i=f j) : (M:ℤ) ∣ i-j :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp
      (by rw [Int.cast_sub];exact sub_eq_zero.mpr d)
  refine ⟨A,B,x,y,?_,?_,?_,?_,lift g⟩
  · have z : f (mul n A (factor n B)).s=f (k*1) := congrArg Vec.s p
    exact lift (by rwa [mul_one] at z)
  · have z : f (mul n A (factor n B)).t=f (k*0) := congrArg Vec.t p
    simpa only [mul_zero,sub_zero] using lift z
  · exact lift (congrArg re q)
  exact lift (congrArg im q)

variable {x y : ℤ}

theorem Rows.scale (h : Rows n 1 m A B x y) :
    Rows n 27 m (sc 3 A) (sc 3 B) x y := by
  obtain ⟨r,s,u,v,w⟩ := h
  have p : mul n (sc 3 A) (factor n (sc 3 B))=sc 27 (mul n A (factor n B)) := by
    have e : (3:Eis)=put (3:ℤ) := by
      rw [show (3:Eis)=((3:ℤ):Eis) by simp]
      apply QuadraticAlgebra.ext <;> simp [put]
    rw [e,factor_sc,mul_scaled]
    norm_num
  have e (t : Eis) : (3:Eis)^3*t=⟨27*t.re,27*t.im⟩ := by
    rw [show (3:Eis)^3=((27:ℤ):Eis) by norm_num]
    apply QuadraticAlgebra.ext <;> simp
  have l (a b : ℤ) (d : m ∣ a-1*b) : m∣27*a-27*b := by
    rw [one_mul] at d
    rw [←mul_sub]
    exact dvd_mul_of_dvd_right d _
  constructor
  · rw [p]; simpa only [sc,mul_one] using l _ 1 (by simpa only [mul_one] using r)
  · rw [p]; exact dvd_mul_of_dvd_right s _
  · rw [norm_sc,e];exact l _ _ u
  · rw [norm_sc,e];exact l _ _ v
  rw [norm_sc]
  norm_num
  exact l _ _ w

#print axioms integral_rows
#print axioms Rows.scale

end ThreeCubesResearch.CycleGrid
