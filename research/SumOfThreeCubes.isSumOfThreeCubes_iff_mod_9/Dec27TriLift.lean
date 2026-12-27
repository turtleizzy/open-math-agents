import Dec27TriShort

/-! Lifting two factors of S³−nd³. The third is obtained by a divided adjugate.
Shared factors between x and y are allowed. -/
namespace ThreeCubesResearch.ThreeFactors
open NormGrid

variable {n s d x y z a b w : ℤ} {A B C : Vec ℤ}

def base (s d : ℤ) : Vec ℤ := ⟨s,-d,0⟩
def triple (n : ℤ) (A B C : Vec ℤ) := mul n (mul n A B) C

theorem base_norm (n s d : ℤ) : N n (base s d) = s^3-n*d^3 := by
  simp only [base,N]
  ring

theorem prod_norm (n : ℤ) (A B C : Vec ℤ) :
    N n (triple n A B C) = N n A*N n B*N n C := by
  simp only [triple,NormGrid.norm_mul]

structure Lift (n a b s d x y z : ℤ) (A B C : Vec ℤ) : Prop where
  left : Allowed n a
  right : Allowed n b
  smA : Small n x A
  smB : Small n y B
  nA : N n A=a*x
  nB : N n B=b*y
  nC : N n C=3*(a*b)^2*z
  product : triple n A B C=sc (a*b) (base s d)

theorem Lift.row (h : Lift n a b s d x y z A B C) :
    3*x*y*z=s^3-n*d^3 := by
  have ht := congrArg (N n) h.product
  rw [prod_norm,norm_sc,base_norm,h.nA,h.nB,h.nC] at ht
  have ha := h.left.1
  have hb := h.right.1
  apply mul_left_cancel₀ (pow_ne_zero 3 (mul_ne_zero (by omega : a≠0) (by omega : b≠0)))
  linear_combination ht

theorem adj_scale (hm : x*y ∣ n-w^3) (hs : x*y ∣ s-d*w)
    (hA : x ∣ ev w A) (hB : y ∣ ev w B) :
    ∃ C, mul n (base s d) (adj n (mul n A B)) = sc (x*y) C := by
  have hd : x*y ∣ ev w (mul n A B) := by
    rw [eval_mul]
    exact dvd_add (mul_dvd_mul hA hB) (dvd_mul_of_dvd_left hm _)
  obtain ⟨T,e⟩ := divides_adjoint hm hd
  obtain ⟨k,hk⟩ := hs
  let Q := adj n (mul n A B)
  have hf : mul n (thetaSub w) Q=sc (x*y) T := e
  refine ⟨⟨k*Q.r-d*T.r,k*Q.s-d*T.s,k*Q.t-d*T.t⟩,?_⟩
  let U := mul n (thetaSub w) Q
  have hg : mul n (base s d) Q =
      ⟨(s-d*w)*Q.r-d*U.r,(s-d*w)*Q.s-d*U.s,(s-d*w)*Q.t-d*U.t⟩ := by
    apply Vec.ext <;> simp only [base,U,mul,thetaSub] <;> ring
  change mul n (base s d) Q = _
  have hu : U = sc (x*y) T := hf
  rw [hg,hu,hk]
  apply Vec.ext <;> simp only [sc] <;> ring

theorem lift_mod (hn : ReciprocalPlane.Noncube n)
    (hxy : x*y≠0) (h : 3*x*y*z=s^3-n*d^3)
    (hm : x*y ∣ n-w^3) (hs : x*y ∣ s-d*w) :
    ∃ a b A B C, Lift n a b s d x y z A B C := by
  have hx : x≠0 := left_ne_zero_of_mul hxy
  have hy : y≠0 := right_ne_zero_of_mul hxy
  obtain ⟨a,A,ha,sa,da,na⟩ := short hn hx ((dvd_mul_right x y).trans hm)
  obtain ⟨b,B,hb,sb,db,nb⟩ := short hn hy ((dvd_mul_left y x).trans hm)
  obtain ⟨C,hc⟩ := adj_scale hm hs da db
  have prod : triple n A B C=sc (a*b) (base s d) := by
    apply sc_inj hxy
    unfold triple
    rw [NormGrid.mul_comm n _ C,←mul_sc,←hc,adj_cancel,NormGrid.norm_mul,na,nb]
    apply Vec.ext <;> simp only [sc] <;> ring
  refine ⟨a,b,A,B,C,ha,hb,sa,sb,na,nb,?_,prod⟩
  have eq := congrArg (N n) prod
  rw [prod_norm,norm_sc,base_norm,na,nb,←h] at eq
  have fa := ha.1
  have fb := hb.1
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by omega : a≠0) (by omega : b≠0)) hxy)
  linear_combination eq

theorem lift (hn : ReciprocalPlane.Noncube n) (h : 3*x*y*z=s^3-n) :
    ∃ a b A B C, Lift n a b s 1 x y z A B C := by
  have hxy : x*y≠0 := by
    intro he
    apply hn s
    linear_combination h-3*z*he
  apply lift_mod hn hxy (w:=s) (by simpa using h)
  · exact ⟨-3*z,by linear_combination h⟩
  · simp

#print axioms lift_mod
#print axioms lift
end ThreeCubesResearch.ThreeFactors
