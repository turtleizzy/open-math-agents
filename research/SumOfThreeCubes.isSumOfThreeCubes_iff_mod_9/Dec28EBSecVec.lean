import Dec28EBGridScale
import Dec26GridQuadratic

namespace ThreeCubesResearch.FixedGrid

open NormGrid EisensteinResidual QuadraticAlgebra
variable {R : Type*} [CommRing R]

def diff (U V : Vec R) : Vec R := ⟨U.r-V.r,U.s-V.s,U.t-V.t⟩
def plus (U V : Vec R) : Vec R := ⟨U.r+V.r,U.s+V.s,U.t+V.t⟩

theorem prod_assoc (n : R) (X Y Z : Vec R) :
    mul n (mul n X Y) Z = mul n X (mul n Y Z) := by
  apply Vec.ext <;> simp only [mul] <;> ring

theorem prod_shuffle (n : R) (X Y U V : Vec R) :
    mul n (mul n X Y) (mul n U V) = mul n (mul n X U) (mul n Y V) := by
  rw [prod_assoc,←prod_assoc n Y,NormGrid.mul_comm n Y U,prod_assoc n U Y,prod_assoc]

theorem prod_diff (n : R) (X Y Z : Vec R) :
    mul n X (diff Y Z) = diff (mul n X Y) (mul n X Z) := by
  apply Vec.ext <;> simp only [mul,diff] <;> ring

theorem prod_plus (n : R) (X Y Z : Vec R) :
    mul n X (plus Y Z) = plus (mul n X Y) (mul n X Z) := by
  apply Vec.ext <;> simp only [mul,plus] <;> ring

theorem prod_adj (n : R) (X Y : Vec R) :
    mul n X (mul n (adj n X) Y) = sc (N n X) Y := by
  rw [NormGrid.mul_comm n X,NormGrid.mul_comm n (adj n X),adj_cancel]

theorem prod_cancel {n : ℤ} {X Y Z : Vec ℤ} (h : N n X ≠ 0)
    (e : mul n X Y = mul n X Z) : Y=Z := by
  apply sc_inj h
  rw [←prod_adj,←prod_adj n X Z,←prod_assoc,NormGrid.mul_comm n X (adj n X),
    prod_assoc,e,←prod_assoc,NormGrid.mul_comm n (adj n X),prod_assoc]

def cross (n : R) (X Y U V : Vec R) : Vec R :=
  diff (mul n (adj n X) V) (mul n (adj n U) Y)

theorem cross_mul (n : R) (X Y U V : Vec R) :
    mul n (mul n X U) (cross n X Y U V) =
    diff (sc (N n X) (mul n U V)) (sc (N n U) (mul n X Y)) := by
  rw [cross,prod_diff]
  congr 1
  · rw [NormGrid.mul_comm n X U,prod_assoc,prod_adj,NormGrid.mul_comm,mul_sc,
      NormGrid.mul_comm n V]
  rw [prod_assoc,prod_adj,NormGrid.mul_comm,mul_sc,NormGrid.mul_comm n Y]

theorem cast_inj {U V : Vec ℤ} (h : liftE U=liftE V) : U=V := by
  apply Vec.ext
  · exact Int.cast_injective (α:=Eis) (congrArg Vec.r h)
  · exact Int.cast_injective (α:=Eis) (congrArg Vec.s h)
  exact Int.cast_injective (α:=Eis) (congrArg Vec.t h)

theorem cast_prod (n : ℤ) (U V : Vec ℤ) :
    liftE (mul n U V)=mul (n:Eis) (liftE U) (liftE V) := by
  apply Vec.ext <;> simp only [liftE,mul,Int.cast_add,Int.cast_mul]

theorem conj_prod (n : ℤ) (B D : Vec Eis) :
    conj (mul (n:Eis) B D)=mul (n:Eis) (conj B) (conj D) := by
  apply Vec.ext <;> simp only [mul,conj,star_add,star_mul,star_intCast] <;> ring

theorem cast_factor (n : ℤ) (B : Vec Eis) :
    liftE (factor n B)=mul (n:Eis) B (conj B) := R_cast n B

theorem factor_mul (n : ℤ) (B D : Vec Eis) :
    factor n (mul (n:Eis) B D)=mul n (factor n B) (factor n D) := by
  apply cast_inj
  rw [cast_prod,cast_factor,cast_factor,cast_factor,conj_prod,prod_shuffle]

#print axioms cross_mul
#print axioms factor_mul

end ThreeCubesResearch.FixedGrid
