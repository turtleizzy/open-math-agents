import Dec28EBSecIdentity

/-! Directional derivatives of the cubic adjugate and of the factored secant law. -/
namespace ThreeCubesResearch.FixedGrid

open NormGrid EisensteinResidual QuadraticAlgebra

variable {R : Type*} [CommRing R]

def dN (n : R) (X U : Vec R) : R := 3*(mul n (adj n X) U).r
def dM (n : R) (X U Y V : Vec R) := plus (mul n U Y) (mul n X V)

def dadj (n : R) (X U : Vec R) : Vec R :=
  diff (diff (adj n (plus X U)) (adj n X)) (adj n U)

def dcross (n : R) (X U Y V : Vec R) :=
  diff (mul n (dadj n X U) Y) (mul n (adj n X) V)

theorem adj_prod (n : R) (X Y : Vec R) :
    adj n (mul n X Y) = mul n (adj n X) (adj n Y) := by
  apply Vec.ext <;> simp only [adj,mul] <;> ring

theorem adj_prod_val (n : R) (X Y U : Vec R) :
    mul n (adj n (mul n X Y)) (mul n U Y) = sc (N n Y) (mul n (adj n X) U) := by
  rw [adj_prod,prod_shuffle,←prod_assoc,adj_cancel]

theorem dN_mul (n : R) (X U Y V : Vec R) :
    dN n (mul n X Y) (dM n X U Y V) = dN n X U * N n Y + N n X * dN n Y V := by
  have t : mul n (adj n (mul n X Y)) (mul n X V) = sc (N n X) (mul n (adj n Y) V) := by
    rw [NormGrid.mul_comm n X Y,NormGrid.mul_comm n X V,adj_prod_val]
  rw [dN,dM,prod_plus,adj_prod_val,t]
  simp only [dN,plus,sc]
  ring

theorem dM_assoc (n : R) (X U Y V Z W : Vec R) :
    dM n (mul n X Y) (dM n X U Y V) Z W =
      dM n X U (mul n Y Z) (dM n Y V Z W) := by
  have r (A B C : Vec R) :
      mul n (plus A B) C=plus (mul n A C) (mul n B C) := by
    rw [NormGrid.mul_comm,prod_plus,NormGrid.mul_comm n C A,NormGrid.mul_comm n C B]
  simp only [dM,r,prod_plus,prod_assoc]
  apply Vec.ext <;> simp only [plus,add_assoc]

theorem dM_comm (n : R) (X U Y V : Vec R) :
    dM n X U Y V=dM n Y V X U := by
  rw [dM,dM,NormGrid.mul_comm n U Y,NormGrid.mul_comm n X V]
  apply Vec.ext <;> simp only [plus,add_comm]

theorem dadj_cancel (n : R) (X U Y : Vec R) :
    mul n X (mul n (dadj n X U) Y) =
      diff (sc (dN n X U) Y) (mul n U (mul n (adj n X) Y)) := by
  apply Vec.ext <;> simp only [mul,dadj,adj,plus,diff,sc,dN] <;> ring

theorem dcross_mul (n : R) (X U Y V : Vec R) :
    mul n (mul n X X) (dcross n X U Y V) =
      delta (dM n X U Y V) (mul n X Y) (dN n X U) (N n X) := by
  have t : mul n X (mul n U (mul n (adj n X) Y)) = sc (N n X) (mul n U Y) := by
    rw [←prod_assoc,NormGrid.mul_comm n X U,prod_assoc,prod_adj,NormGrid.mul_comm,mul_sc,
      NormGrid.mul_comm n Y]
  rw [prod_assoc,dcross,prod_diff,dadj_cancel,prod_adj,prod_diff,prod_diff,t,
    NormGrid.mul_comm n X (sc _ Y),mul_sc,NormGrid.mul_comm n Y X,
    NormGrid.mul_comm n X (sc _ V),mul_sc,NormGrid.mul_comm n V X]
  apply Vec.ext <;> simp only [delta,diff,sc,dM,plus] <;> ring

#print axioms dN_mul
#print axioms dcross_mul

end ThreeCubesResearch.FixedGrid
