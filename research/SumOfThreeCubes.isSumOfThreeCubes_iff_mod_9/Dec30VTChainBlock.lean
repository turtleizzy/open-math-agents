import Dec30VTChainGate

/-! All ordered pairs of distinct pivots from the first seed are excluded. -/
namespace ThreeCubesResearch.VT.Curve

open Bridge.Turn

set_option maxHeartbeats 3400000

variable {w : ℤ}

def A (w : ℤ) := (w+1)^2
def B (w : ℤ) := v w*w^3
def C (w : ℤ) := -(w+1)*v w^2
def D (w : ℤ) := -w*(w+1)*v w

def Block (w a b c : ℤ) :=
  ¬Chain w a b c ∧ ¬Chain w a c b ∧ ¬Chain w b a c ∧
  ¬Chain w b c a ∧ ¬Chain w c a b ∧ ¬Chain w c b a

theorem obstruction_table (h : w%9=4) :
    ¬27∣delta w (A w) (B w) (C w) ((w+1)^2) ∧
    ¬27∣delta w (A w) (C w) (B w) 1 ∧
    ¬27∣delta w (B w) (A w) (C w) (v w) ∧
    ¬27∣delta w (B w) (C w) (A w) 1 ∧
    ¬27∣delta w (C w) (A w) (B w) (v w^2) ∧
    ¬27∣delta w (C w) (B w) (A w) (-(w+1)) := by
  unfold delta A B C v
  rw [show w=4+9*(w/9) by omega]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring_nf <;> omega

theorem no_switch (h : w%9=4) : Block w (A w) (B w) (C w) := by
  have i : D w%9=1 := by unfold D v;rw [show w=4+9*(w/9) by omega];ring_nf;omega
  have l : (w+1)^2∣C w^2 := ⟨v w^4,by unfold C;ring⟩
  have j : v w∣C w^2 := ⟨(w+1)^2*v w^3,by unfold C;ring⟩
  have y : v w^2∣B w^2 := ⟨w^6,by unfold B;ring⟩
  have g : -(w+1)∣A w^2 := ⟨-(w+1)^3,by unfold A;ring⟩
  obtain ⟨a,b,c,d,e,f⟩ := obstruction_table h
  have z : w≠0 := by omega
  refine ⟨fun t => a (required h ?_ i ?_ ?_ l (one_dvd _) one_ne_zero t),
    fun t => b (required h ?_ i ?_ ?_ (one_dvd _) l one_ne_zero t),
    fun t => c (required h ?_ i ?_ ?_ j (one_dvd _) z t),
    fun t => d (required h ?_ i ?_ ?_ (one_dvd _) j z t),
    fun t => e (required h ?_ i ?_ ?_ y g one_ne_zero t),
    fun t => f (required h ?_ i ?_ ?_ g y one_ne_zero t)⟩
  all_goals
    simp only [A,B,C,D,v]
    rw [show w=4+9*(w/9) by omega]
    ring_nf <;> omega

theorem same (w a b c : ℤ) (h : a+b+c=3*w) (p : ¬Chain w b a c) (f g u v : ℤ) :
    ¬ Target w (a*f*g*u*v) (b*f^2*u^2) (c*g^2*v^2) := by
  intro t
  apply p
  refine ⟨1,1,f*u,g*v,by linear_combination h,?_⟩
  rw [show b*1*1*(f*u)^2=b*f^2*u^2 by ring,show a*1^2*(f*u)*(g*v)=a*f*g*u*v by ring,
    show c*1^2*(g*v)^2=c*g^2*v^2 by ring]
  obtain ⟨i,j,k,l⟩ := t.prim
  exact ⟨by linear_combination t.sum,⟨j,i,k,by linear_combination l⟩,t.mid,t.left,t.right⟩

#print axioms obstruction_table
#print axioms no_switch
#print axioms same

end ThreeCubesResearch.VT.Curve
