import Dec27TriScale

/-! Adjusting only the last factor to change the scale and preserve congruences. -/
namespace ThreeCubesResearch.ThreeFactors
open NormGrid

variable {n a b x y z s d m t j l : ℤ} {A B C : Vec ℤ}

def blend (u v : ℤ) (P Q : Vec ℤ) : Vec ℤ :=
  ⟨u*P.r+v*Q.r,u*P.s+v*Q.s,u*P.t+v*Q.t⟩

def change (n m t j l : ℤ) (A B C : Vec ℤ) :=
  blend t (3*m) C (mul n (base j l) (adj n (mul n A B)))

def congruent (m : ℤ) (P Q : Vec ℤ) :=
  P.r ≡ Q.r [ZMOD m] ∧ P.s ≡ Q.s [ZMOD m] ∧ P.t ≡ Q.t [ZMOD m]

theorem change_product (h : Lift n a b s d x y z A B C) (m t j l : ℤ) :
    triple n A B (change n m t j l A B C) =
      sc (a*b) (base (t*s+3*x*y*m*j) (t*d+3*x*y*m*l)) := by
  have pair (P Q : Vec ℤ) :
      triple n A B (blend t (3*m) P Q) = blend t (3*m) (triple n A B P) (triple n A B Q) := by
    apply Vec.ext <;> simp only [triple,blend,mul] <;> ring
  have e : triple n A B (mul n (base j l) (adj n (mul n A B))) =
      sc (a*x*(b*y)) (base j l) := by
    unfold triple
    rw [NormGrid.mul_comm,adj_cancel,NormGrid.norm_mul,h.nA,h.nB]
  unfold change
  rw [pair,h.product,e]
  apply Vec.ext <;> simp only [sc,base,blend] <;> ring

def diff3 (u r w : ℤ) := w*(u^2+u*(u+r*w)+(u+r*w)^2)

theorem cube_step (u r w : ℤ) : (u+r*w)^3 = u^3+r*diff3 u r w := by
  unfold diff3
  ring

def moved (n s d x y z m t j l : ℤ) :=
  t^3*z+m*(diff3 (t*s) (3*x*y*m) j-n*diff3 (t*d) (3*x*y*m) l)

theorem move_row (eq : 3*x*y*z=s^3-n*d^3) (m t j l : ℤ) :
    3*x*y*moved n s d x y z m t j l = (t*s+3*x*y*m*j)^3-n*(t*d+3*x*y*m*l)^3 := by
  rw [cube_step,cube_step (t*d)]
  unfold moved
  linear_combination t^3*eq

theorem Lift.move (h : Lift n a b s d x y z A B C) (hxy : x*y≠0) (m t j l : ℤ) :
    Lift n a b (t*s+3*x*y*m*j) (t*d+3*x*y*m*l) x y (moved n s d x y z m t j l)
      A B (change n m t j l A B C) := by
  have prod := change_product h m t j l
  refine ⟨h.left,h.right,h.smA,h.smB,h.nA,h.nB,?_,prod⟩
  have eq := congrArg (N n) prod
  rw [prod_norm,norm_sc,base_norm,h.nA,h.nB,←move_row h.row] at eq
  have fa := h.left.1
  have fb := h.right.1
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by omega : a≠0) (by omega : b≠0)) hxy)
  linear_combination eq

theorem residues (ht : t ≡ 1 [ZMOD m]) (n s d x y z j l : ℤ) (A B C : Vec ℤ) :
    t*s+3*x*y*m*j ≡ s [ZMOD m] ∧ moved n s d x y z m t j l ≡ z [ZMOD m] ∧
    congruent m (change n m t j l A B C) C := by
  have shift {a : ℤ} (ha : a ≡ 1 [ZMOD m]) (u v : ℤ) :
      a*u+m*v ≡ u [ZMOD m] := by
    have vv : m*v ≡ 0 [ZMOD m] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)
    simpa using (ha.mul_right u).add vv
  refine ⟨?_,shift (ht.pow 3 |>.trans (by simp)) z _,?_⟩
  · rw [show 3*x*y*m*j=m*(3*x*y*j) by ring]
    exact shift ht s _
  · have h (u v : ℤ) : t*u+3*m*v ≡ u [ZMOD m] := by
      rw [show 3*m*v=m*(3*v) by ring]
      exact shift ht u _
    exact ⟨h _ _,h _ _,h _ _⟩

#print axioms Lift.move
#print axioms residues
end ThreeCubesResearch.ThreeFactors
