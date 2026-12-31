import Dec30VTFork
import Dec30NXKappa

/-! A moving level in the classes of twelve with one integer cube at each step. -/
namespace ThreeCubesResearch.VT.Fork.Spur

open NX.Toric

set_option maxHeartbeats 2100000

structure Point where
  x : ℤ
  y : ℤ
  sol : 12*x^2-11*y^2=1
  xp : 0<x
  yp : 0<y
  dx : 3∣x
  dy : y%9=2

namespace Point

def w (p : Point) := 2*p.y
def v (p : Point) := 6*p.x-p.y
def g (p : Point) := -6*p.x-p.y
def n (p : Point) := 3*p.w

def left (p : Point) := C p.v p.g
def middle (p : Point) := B p.w (-2) 1
def right (p : Point) := A p.v 1 p.g
def bottom (p : Point) := D p.w (-2) p.v 1 p.g

variable (p : Point)

theorem wp : 0<p.w := by have := p.yp;unfold w;omega
theorem level : p.n%27=12 := by have := p.dy;unfold n w;omega
theorem vr : p.v%9=7 := by have := p.dx;have := p.dy;unfold v;omega
theorem gp : p.g<0 := by have := p.xp;have := p.yp;unfold g;omega

theorem vp : 0<p.v := by
  unfold v
  have := p.sol
  by_contra! l
  nlinarith [p.xp, mul_nonneg (show 0≤6*p.x from by have := p.xp;omega)
    (sub_nonneg.mpr (show 6*p.x≤p.y from by omega)),sq_nonneg (p.y-6*p.x)]

theorem data : Data p.w (-2) p.v 1 p.g (-1) := by
  apply single
  · have := p.dy;unfold w;omega
  · unfold w v g
    linear_combination 3*p.sol
  · unfold w v g
    ring
  · unfold Int.ModEq v g
    have := p.dx
    omega
  have := p.vr
  omega

theorem exact_middle : p.middle=(-2*p.w)^3 := by unfold middle B;ring

theorem full : Full (3*p.n) p.left p.middle p.right p.bottom := by
  obtain ⟨⟨i,a⟩,⟨j,b⟩,k,c⟩ := p.data.full
  exact ⟨⟨k,c.tripled (dvd_mul_right _ _)⟩,⟨j,b.tripled (dvd_mul_right _ _)⟩,
    i,a.tripled (dvd_mul_right _ _)⟩

theorem mixed : Mixed p.n p.left p.middle p.right p.bottom := by
  have t := p.data.row
  obtain ⟨a,b,c,e⟩ := p.data.primitive
  have l : p.right<0 := by
    unfold right A
    exact mul_neg_of_pos_of_neg (mul_pos (pow_pos p.vp _) one_pos) p.gp
  have m : 0<p.bottom := by
    unfold bottom D
    rw [show p.w*(-2)*1*p.v*p.g=2*p.w*p.v*(-p.g) by ring]
    exact mul_pos (mul_pos (mul_pos (by decide) p.wp) p.vp) (neg_pos.mpr p.gp)
  refine ⟨⟨?_,?_⟩,⟨c,b,a,?_⟩,m.ne',mul_neg_of_neg_of_pos l m⟩
  · unfold left middle right n
    linear_combination t.level
  · unfold left middle right bottom
    linear_combination t.cube
  unfold left middle right
  linear_combination e

/-- The particular starting row cannot itself solve the integer-cube problem. -/
theorem obstruction : ¬Trivial p.left p.middle := by
  intro t
  have c : IsCoprime p.v p.g := by
    obtain ⟨a,b,h⟩ := p.data.units.1
    exact ⟨a-b,-b,by rw [show p.g= -p.w-p.v by unfold g w v;ring];linear_combination h⟩
  obtain ⟨z,_,_,e,_,_⟩ := p.mixed.row.ratio p.mixed.dn p.mixed.pr t
  obtain ⟨y,i⟩ := (Int.eq_pow_of_mul_eq_pow_odd (c.pow_right (n:=2))
    (by decide : Odd 3) (show p.v*p.g^2=z^3 from e)).1
  have k : (p.v:ZMod 9)=(7:ℤ) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (show p.v≡7 [ZMOD 9] from p.vr)
  rw [i] at k
  push_cast at k
  exact (by decide : ∀ x : ZMod 9, x^3≠7) (y:ZMod 9) k

theorem grid {m : ℤ} (j : m=p.n ∨ m= -p.n) :
    Grid m (Full (3*m)) ∧ ∀ bad : Finset ℚ,
      Grid m (fun a b c d => Full (3*m) a b c d ∧ Free bad a c) := by
  apply p.data.grid j p.wp
  left
  unfold A
  exact mul_neg_of_pos_of_neg (mul_pos (pow_pos p.vp _) one_pos) p.gp

#print axioms full
#print axioms mixed
#print axioms obstruction
#print axioms grid

end Point

end ThreeCubesResearch.VT.Fork.Spur
