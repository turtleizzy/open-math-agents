import Dec26GridCriterion
import Dec26AdjFactor

/-! Compress a nine-coefficient lift using rotation and the adjugate. -/
namespace ThreeCubesResearch.NormGrid.Hermitian

open EisensteinResidual QuadraticAlgebra Factors

def rot (A : Vec ℤ) : Vec Eis :=
  ⟨pair A.r 0, pair 0 A.s, pair (-A.t) (-A.t)⟩

theorem R_rot (n : ℤ) (A : Vec ℤ) : R n (rot A)=adj n A := by
  apply Vec.ext <;> simp only [R,rot,pair,adj,polar,norm_formula] <;> ring

theorem N_rot (n : ℤ) (A : Vec ℤ) : N (n:Eis) (rot A) = ((N n A:ℤ):Eis) := by
  apply QuadraticAlgebra.ext <;>
    simp only [N,rot,pair,pow_succ,pow_zero,re_one,im_one,re_add,im_add,
      re_sub,im_sub,re_mul,im_mul,re_intCast,im_intCast,re_ofNat,im_ofNat,Int.cast_id] <;> ring

theorem N_adj {S : Type*} [CommRing S] (n : S) (B : Vec S) :
    N n (adj n B) = (N n B)^2 := by
  simp only [N,adj]
  ring

theorem R_mul (n : ℤ) (B C : Vec Eis) :
    R n (mul (n:Eis) B C)=mul n (R n B) (R n C) := by
  have eq : conj (mul (n:Eis) B C) = mul (n:Eis) (conj B) (conj C) := by
    apply Vec.ext <;> simp only [conj,mul,star_add,star_mul,star_intCast] <;> ring
  have cast (P Q : Vec ℤ) : liftE (mul n P Q)=mul (n:Eis) (liftE P) (liftE Q) := by
    apply Vec.ext <;> simp [liftE,mul]
  suffices e : liftE (R n (mul (n:Eis) B C))=liftE (mul n (R n B) (R n C)) by
    apply Vec.ext
    · exact Int.cast_injective (α:=Eis) (congrArg Vec.r e)
    · exact Int.cast_injective (α:=Eis) (congrArg Vec.s e)
    · exact Int.cast_injective (α:=Eis) (congrArg Vec.t e)
  rw [R_cast,eq,cast,R_cast,R_cast,assoc,assoc,←assoc _ C,
    NormGrid.mul_comm _ C (conj B),assoc _ (conj B)]

theorem R_adj (n : ℤ) (B : Vec Eis) : R n (adj (n:Eis) B)=adj n (R n B) := by
  have eq : conj (adj (n:Eis) B) = adj (n:Eis) (conj B) := by
    apply Vec.ext <;> simp only [conj,adj,star_sub,star_mul,star_pow,star_intCast] <;> ring
  have cast (P : Vec ℤ) : liftE (adj n P)=adj (n:Eis) (liftE P) := by
    apply Vec.ext <;> simp [liftE,adj]
  suffices e : liftE (R n (adj (n:Eis) B))=liftE (adj n (R n B)) by
    apply Vec.ext
    · exact Int.cast_injective (α:=Eis) (congrArg Vec.r e)
    · exact Int.cast_injective (α:=Eis) (congrArg Vec.s e)
    · exact Int.cast_injective (α:=Eis) (congrArg Vec.t e)
  rw [R_cast,eq,cast,R_cast,adj_mul]

def compress (n : ℤ) (A : Vec ℤ) (B : Vec Eis) : Vec Eis :=
  mul (n:Eis) (rot A) (adj (n:Eis) B)

def phase (n : ℤ) (q : Eis) (D : Vec Eis) := (star q)^2 * N (n:Eis) D

variable {n z : ℤ} {C q : Eis} {A : Vec ℤ} {B : Vec Eis}

theorem compressed_row (h : Lift n q A B C z) :
    R n (compress n A B) = sc (q.norm^2) ⟨z^2,z,1⟩ := by
  rw [compress,R_mul,R_rot,R_adj,←adj_mul,h.row]
  apply Vec.ext <;> simp only [adj,sc,thetaSub] <;> ring

theorem compressed_phase (h : Lift n q A B C z) :
    phase n q (compress n A B) = (↑(q.norm^4*(C.re+C.im)):Eis)*C^2 := by
  rw [phase,compress,norm_mul,N_rot,N_adj,h.col,h.balance]
  push_cast
  rw [norm_eis]
  ring

#print axioms compressed_row
#print axioms compressed_phase
end ThreeCubesResearch.NormGrid.Hermitian
