import Dec26GridCubic
import Dec27IDTwist

/-! A pure cubic norm supplies the twisted cubic equations by a linear system. -/

namespace ThreeCubesResearch.ID.Twist
open NormGrid

variable {n p q r : ℚ} {E : Vec ℚ}

def det (n : ℚ) (E : Vec ℚ) := (1-E.r)*E.s+n*E.t*(2+E.t)

def P (n : ℚ) (E : Vec ℚ) := (1-E.r)/det n E
def Q (n : ℚ) (E : Vec ℚ) := -n*(2+E.t)/det n E
def R (n : ℚ) (E : Vec ℚ) := E.s*Q n E - E.r*P n E

theorem linear (hj : det n E ≠ 0) :
    mul n E ⟨Q n E,-P n E,0⟩ = ⟨Q n E+2*n*P n E,R n E,-1⟩ := by
  apply Vec.ext <;> simp only [mul,R,P,Q] <;> field_simp <;> unfold det <;> ring

theorem pullback (hn : N n E=(1-n)^2)
    (he : mul n E ⟨q,-p,0⟩ = ⟨q+2*n*p,r,-1⟩) :
    equation n (1-n) p (q+2*p) r=0 := by
  have h := norm_mul n E ⟨q,-p,0⟩
  rw [he,hn] at h
  simp only [N] at h
  unfold equation
  linear_combination h

theorem twistNorm (hn : N n E=(1-n)^2) (hj : det n E ≠ 0) :
    equation n (1-n) (P n E) (Q n E+2*P n E) (R n E)=0 :=
  pullback hn (linear hj)

theorem fromNorm (hn : N n E=(1-n)^2) (hj : det n E ≠ 0)
    (hp : E.r ≠ 1) (hk : n ≠ 1)
    (hd : (R n E)^2+(Q n E+2*P n E)*n ≠ 0) :
    ∃ x y z : ℚ, x^3+y^3+z^3=n ∧
      x+y=3*(1-n)*(P n E)^2*n/((R n E)^2+(Q n E+2*P n E)*n) := by
  have h := formulas (show P n E ≠ 0 from div_ne_zero (sub_ne_zero.mpr hp.symm) hj)
    (sub_ne_zero.mpr hk.symm) hd
  exact ⟨_,_,_,h.representation (twistNorm hn hj)⟩

variable (n : ℚ) (U V : Vec ℚ)

/-- The norm of U+ωV over the cubic algebra. -/
def rel : Vec ℚ :=
  let A := mul n U U
  let B := mul n U V
  let C := mul n V V
  ⟨A.r-B.r+C.r, A.s-B.s+C.s, A.t-B.t+C.t⟩

/-- The norm after sending γ to ωγ. -/
def rot : Vec ℚ :=
  rel n ⟨U.r,-V.s,V.t-U.t⟩ ⟨V.r,U.s-V.s,-U.t⟩

set_option maxHeartbeats 1400000 in
theorem norm_rot : N n (rot n U V) = N n (rel n U V) := by
  simp only [rot,rel,mul,N]
  ring

theorem norm_adj : N n (adj n U) = N n U ^ 2 := by
  simp only [adj,N]
  ring

def factor : Vec ℚ :=
  sc (N n (rot n U V))⁻¹
    (mul n ⟨1,1,1⟩ (mul n (rel n U V) (adj n (rot n U V))))

theorem norm_factor (h : N n (rot n U V) ≠ 0) : N n (factor n U V)=(1-n)^2 := by
  have hb : N n ⟨1,1,1⟩ = (1-n)^2 := by simp only [N]; ring
  unfold factor
  rw [norm_sc,NormGrid.norm_mul,NormGrid.norm_mul,hb,norm_adj,← norm_rot]
  field_simp

#print axioms linear
#print axioms twistNorm
#print axioms fromNorm
#print axioms norm_factor

end ThreeCubesResearch.ID.Twist
