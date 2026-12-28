import Dec28EBTanAlg

/-! Relative norms and directional derivatives under the Eisenstein involution. -/
namespace ThreeCubesResearch.FixedGrid

open NormGrid EisensteinResidual QuadraticAlgebra

def dfactor (n : ℤ) (B V : Vec Eis) :=
  diff (diff (factor n (plus B V)) (factor n B)) (factor n V)

def dpartner (n : ℤ) (A U : Vec ℤ) (B V : Vec Eis) :=
  dM (n:Eis) (liftE A) (liftE U) (conj B) (conj V)

theorem cast_dM (n : ℤ) (X U Y V : Vec ℤ) :
    liftE (dM n X U Y V) = dM (n:Eis) (liftE X) (liftE U) (liftE Y) (liftE V) := by
  have p (A B : Vec ℤ) : liftE (plus A B)=plus (liftE A) (liftE B) := by
    apply Vec.ext <;> simp only [liftE,plus,Int.cast_add]
  rw [dM,p,cast_prod,cast_prod];rfl

theorem cast_dfactor (n : ℤ) (B V : Vec Eis) :
    liftE (dfactor n B V) = dM (n:Eis) B V (conj B) (conj V) := by
  have p (X Y : Vec ℤ) : liftE (diff X Y)=diff (liftE X) (liftE Y) := by
    apply Vec.ext <;> simp only [liftE,diff,Int.cast_sub]
  have u (X Y : Vec Eis) : conj (plus X Y)=plus (conj X) (conj Y) := by
    apply Vec.ext <;> simp only [conj,plus,star_add]
  rw [dfactor,p,p,cast_factor,cast_factor,cast_factor,u]
  apply Vec.ext <;> simp only [mul,plus,diff,dM] <;> ring

theorem cast_dN (n : ℤ) (X U : Vec ℤ) :
    ((dN n X U:ℤ):Eis) = dN (n:Eis) (liftE X) (liftE U) := by
  simp only [dN,adj,mul,liftE,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_ofNat]

theorem conj_dN (n : ℤ) (B V : Vec Eis) :
    dN (n:Eis) (conj B) (conj V)=star (dN (n:Eis) B V) := by
  simp only [dN,adj,mul,conj,star_mul,star_add,star_sub,star_intCast,star_ofNat,star_pow]
  ring

theorem dN_factor (n : ℤ) (B V : Vec Eis) :
    dN n (factor n B) (dfactor n B V) = polar (dN (n:Eis) B V) (N (n:Eis) B) := by
  apply Int.cast_injective (α:=Eis)
  rw [cast_dN,cast_factor,cast_dfactor,dN_mul,norm_conj,conj_dN,polar_cast]

theorem partner_variation (n : ℤ) (A U : Vec ℤ) (B V : Vec Eis) :
    dM (n:Eis) B V (mul (n:Eis) (liftE A) (conj B)) (dpartner n A U B V) =
    liftE (dM n A U (factor n B) (dfactor n B V)) := by
  rw [cast_dM,cast_factor,cast_dfactor,dpartner,←dM_assoc,NormGrid.mul_comm (n:Eis) B,
    dM_comm (n:Eis) B V,dM_assoc]

#print axioms dN_factor
#print axioms partner_variation

end ThreeCubesResearch.FixedGrid
