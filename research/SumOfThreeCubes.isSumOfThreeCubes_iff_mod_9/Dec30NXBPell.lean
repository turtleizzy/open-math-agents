import Dec30NXBStart

/-! Pell moves on both representatives of discriminant 465. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Binary

def X (v s t x y : ℤ) := (s+25*t)*x-16*v*t*y
def Y (u s t x y : ℤ) := 2*u*t*x+(s-25*t)*y

def A (u e x : ℤ) := e*u*x^2
def B (v e y : ℤ) := e*8*v*y^2
def C (e x y : ℤ) := e*(-25)*x*y
def D (e x y : ℤ) := e*(-10)*x*y

variable {w u v e s t x y : ℤ}

theorem Pair.row (p : Pair w u v e x y) :
    Row (3*w) (C e x y) (B v e y) (A u e x) (D e x y) := by
  have h := p.eq
  unfold value at h
  constructor
  · unfold A B C
    rcases p.par with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · linear_combination h
    linear_combination -h
  unfold A B C D
  rcases p.par with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> ring

theorem Pair.act (p : Pair w u v e x y) (h : s^2-465*t^2=1) (o : 2∣s-1) (j : 2∣t) :
    Pair w u v e (X v s t x y) (Y u s t x y) := by
  have a : Change u (-25) (8*v) u (-25) (8*v)
      (s+25*t) (-(16*v*t)) (2*u*t) (s-25*t) := by
    have b : u*v=5 := by rcases p.par with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide
    constructor
    · rw [show (s+25*t)*(s-25*t)- -(16*v*t)*(2*u*t)=1 by
        linear_combination h+32*t^2*b]
      norm_num
    · linear_combination u*h+32*u*t^2*b
    · linear_combination -25*h-800*t^2*b
    linear_combination 8*v*h+256*v*t^2*b
  have q := a.map x y
  have r := unimodular p.p a.det
  rw [neg_mul,← sub_eq_add_neg] at q r
  refine ⟨p.par,r,q.trans p.eq,?_⟩
  obtain ⟨c,m⟩ := o
  obtain ⟨d,n⟩ := j
  have g : 2∣X v s t x y-x := by
    refine ⟨c*x+25*d*x-8*v*t*y,?_⟩
    unfold X
    linear_combination x*m+25*x*n
  have := p.odd
  omega

#print axioms Pair.row
#print axioms Pair.act
end Toric.Binary

end ThreeCubesResearch.NX
