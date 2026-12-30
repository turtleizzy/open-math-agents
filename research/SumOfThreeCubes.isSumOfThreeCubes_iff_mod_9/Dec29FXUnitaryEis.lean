import Dec29FXUnitaryCyclic
import Mathlib.Data.ZMod.Basic

/-! The marked Eisenstein matrix and reduction of its conjugacy
equation modulo 9 and 3. -/

namespace ThreeCubesResearch.FX.Unitary

open Matrix EisensteinResidual QuadraticAlgebra

abbrev E (m : ℕ) := QuadraticAlgebra (ZMod m) (-1) (-1)
def red (m : ℕ) : Eis →+* E m where
  toFun a := ⟨a.re,a.im⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_one' := by apply QuadraticAlgebra.ext <;> simp
  map_add' := by intro a b; apply QuadraticAlgebra.ext <;> simp
  map_mul' := by intro a b; apply QuadraticAlgebra.ext <;> simp [re_mul,im_mul]

def W : Eis := ⟨0,1⟩
theorem Wtrace : W+star W+1=0 := by
  apply QuadraticAlgebra.ext <;> norm_num [W,star_mk]
theorem Wnorm : W*star W=1 := by
  apply QuadraticAlgebra.ext <;> norm_num [W,star_mk,re_mul,im_mul]

def beta (y z : ℤ) : Eis := ⟨y,z⟩
def target (x y z : ℤ) : Mat Eis :=
  M W (star W) x (beta y z) (star (beta y z)) (y+z)

theorem beta_norm (y z : ℤ) :
    beta y z*star (beta y z)=((y^2-y*z+z^2:ℤ):Eis) := by
  rw [←NormGrid.norm_eis,norm_formula]
  rfl

theorem det_target (x y z : ℤ) : (target x y z).det=((x^3+y^3+z^3:ℤ):Eis) := by
  rw [target,det_M Wnorm,_root_.mul_assoc,beta_norm,←Int.cast_add,←Int.cast_pow,
    ←Int.cast_mul,←Int.cast_add,marked]
  congr 1
  ring

theorem det_unitary {A : Mat Eis} (h : Aᴴ*J*A=J) :
    A.det*star A.det=1 := by
  have d : (J (R:=Eis)).det= -1 := by simp [J,det_fin_three]
  have t := congrArg Matrix.det h
  rw [det_mul,det_mul,det_conjTranspose,d] at t
  linear_combination -t

theorem det_shape {a : Eis} (h : a*star a=1)
    (r : (red 3 a).re=0) : a=W ∨ a= -W := by
  rw [←NormGrid.norm_eis,←Int.cast_one (R:=Eis)] at h
  have u : a.norm=1 := Int.cast_injective h
  rw [norm_formula] at u
  have a₁ : a.re^2≤1 := by
    have : 3*a.re^2≤4 := by nlinarith [sq_nonneg (a.re-2*a.im)]
    omega
  have l : a.re=0 := by
    have v : 3 ∣ a.re := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp r
    have p : -1≤a.re ∧ a.re≤1 := by constructor <;> nlinarith
    omega
  rw [l] at u
  have p : a.im=1 ∨ a.im= -1 := by
    have k : (a.im-1)*(a.im+1)=0 := by linear_combination u
    rcases mul_eq_zero.mp k with m|m <;> omega
  rcases p with g|g
  · exact .inl (QuadraticAlgebra.ext l g)
  · exact .inr (QuadraticAlgebra.ext (by simp [W,l]) (by simp [W,g]))

theorem eq_red {m : ℕ} (hm : (9 : ZMod m)=0) {A D B T : Mat Eis}
    (h : A*D=B*A+(9 : Eis) • T) :
    (red m).mapMatrix A*(red m).mapMatrix D=
      (red m).mapMatrix B*(red m).mapMatrix A := by
  have r : (9 : E m)=0 := by
    apply QuadraticAlgebra.ext
    · simpa using hm
    · simp
  have t := congrArg ((red m).mapMatrix (m:=Fin 3)) h
  have z : (red m).mapMatrix ((9 : Eis) • T)=0 := by
    apply Matrix.ext
    intro i j
    change red m ((9 : Eis)*T i j)=0
    rw [map_mul,map_ofNat,r,zero_mul]
  rw [map_mul,map_add,map_mul,z,add_zero] at t
  exact t

theorem det_mod9 {A T : Mat Eis} {x y z n : ℤ}
    (ha : Aᴴ*J*A=J) (h : A*X (n:Eis)=target x y z*A+(9 : Eis) • T) :
    n≡x^3+y^3+z^3 [ZMOD 9] := by
  have a := det_unitary ha
  have p : IsUnit A.det := ⟨⟨A.det,star A.det,a,by rw [_root_.mul_comm,a]⟩,rfl⟩
  have u := congrArg Matrix.det (eq_red (m:=9) (by decide) h)
  rw [det_mul,det_mul,←RingHom.map_det,←RingHom.map_det,←RingHom.map_det,
    _root_.mul_comm ((red 9) (target x y z).det)] at u
  have g := (p.map (red 9)).mul_left_cancel u
  have d : (X (n:Eis)).det=n := by simp [X,det_fin_three]
  rw [d,det_target] at g
  apply (ZMod.intCast_eq_intCast_iff _ _ 9).mp
  have z' := congrArg QuadraticAlgebra.re g
  change (((n:Eis).re):ZMod 9)=((((x^3+y^3+z^3:ℤ):Eis).re):ZMod 9) at z'
  simp only [re_intCast,Int.cast_id] at z'
  exact z'

#print axioms Wnorm
#print axioms det_target
#print axioms det_shape
#print axioms det_mod9

end ThreeCubesResearch.FX.Unitary
