import HardQuadraticCoordinate
import HardQuadraticSecant
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

namespace ThreeCubesResearch.HardQuadraticPellSecant

open HardQuadraticSecant (Mark On Aligned)

/-- The original parameter is v=w−1. -/
def Pell (w u : ℤ) : Prop := u^2 = 1872*w^2+2925*w+9
def nextW (w u : ℤ) : ℤ := 842401*w+19470*u+658125
def nextU (w u : ℤ) : ℤ := 36447840*w+842401*u+28474875

theorem norm_unit : (842401:ℤ)^2-13*233640^2=1 := by norm_num

theorem Pell.step {w u : ℤ} (h : Pell w u) : Pell (nextW w u) (nextU w u) := by
  unfold Pell nextW nextU at *
  linear_combination h

theorem integral_original {w u : ℤ} (h : Pell w u) :
    (1-u)^3+(1+u)^3+(-17)^3=HardQuadraticCoordinate.target (w-1) := by
  unfold Pell at h
  unfold HardQuadraticCoordinate.target
  linear_combination 6*h

def orbit : ℕ → ℤ × ℤ
  | 0 => (0,3)
  | k+1 =>
    let h := orbit k
    (nextW h.1 h.2,nextU h.1 h.2)

theorem orbit_properties (k : ℕ) :
    Pell (orbit k).1 (orbit k).2 ∧ (k:ℤ) ≤ (orbit k).1 ∧ 0 < (orbit k).2 := by
  induction k with
  | zero => norm_num [orbit,Pell]
  | succ k ih =>
    obtain ⟨h,hk,hu⟩ := ih
    change Pell (nextW _ _) (nextU _ _) ∧ _ ≤ nextW _ _ ∧ 0 < nextU _ _
    refine ⟨h.step,?_,?_⟩
    · dsimp [nextW]
      omega
    · dsimp [nextU]
      omega

/-- On the residue line at an old denominator prime, the second polar
vanishes only when the integral endpoint's first two cubes cancel. -/
theorem residue_polar {K : Type*} [Field K] {a b x y : K}
    (hy : y≠0) (hf : x^3+y^3=0) (hpol : a*x^2+b*y^2=0) : a^3+b^3=0 := by
  have hx : x^6=y^6 := by linear_combination (x^3-y^3)*hf
  have h : a*x^2= -(b*y^2) := eq_neg_of_add_eq_zero_left hpol
  have he : (a^3+b^3)*y^6=0 := calc
    _ = (a*x^2)^3+(b*y^2)^3 := by linear_combination -a^3*hx
    _ = 0 := by rw [h]; ring
  exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hy)

/-- The denominator of the second residual parameter on the line from
the integral endpoint through (a/d,b/d,c). -/
def residualDen (d a b c x y z : ℤ) : ℤ :=
  let X := a-d*x
  let Y := b-d*y
  let Z := d*(c-z)
  x*X^2+y*Y^2+z*Z^2 + d*(x^2*X+y^2*Y+z^2*Z)

/-- At every prime of the original reduced denominator, the only
possible shared primes of the second residual denominator divide
the endpoint's two-cube residual. -/
theorem old_prime_necessary {p : ℕ} [Fact p.Prime] {n d a b c x y z : ℤ}
    (hp : (p:ℤ)∣d) (hb : ¬(p:ℤ)∣b)
    (hP : a^3+b^3=(n-c^3)*d^3) (hR : x^3+y^3+z^3=n)
    (hQ : (p:ℤ)∣residualDen d a b c x y z) : (p:ℤ)∣n-z^3 := by
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).2 hp
  have nb : (b : ZMod p) ≠ 0 := fun f => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).1 f)
  have h := congrArg (fun j : ℤ => (j : ZMod p)) hP
  push_cast at h
  simp only [hd, zero_pow, ne_eq, Nat.succ_ne_zero, not_false_eq_true, mul_zero] at h
  have g := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hQ
  unfold residualDen at g
  push_cast at g
  simp [hd] at g
  have hz := residue_polar (K:=ZMod p) (a:=(x:ZMod p)) (b:=(y:ZMod p)) (x:=(a:ZMod p)) (y:=(b:ZMod p)) nb h g
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
  rw [←hR]
  push_cast
  linear_combination hz

theorem old_support (v : ℤ) :
    (14844960*v+38610962)*HardQuadraticCoordinate.den v+
      (-107055*v-51696)*(HardQuadraticCoordinate.target v+4913)=169462118 := by
  unfold HardQuadraticCoordinate.den HardQuadraticCoordinate.target
  ring

theorem seed_squarefree_factors : (4857:ℕ)=3*1619 ∧ Nat.Prime 1619 := by norm_num

theorem original_sample :
    let P : Mark ℤ := ⟨25,-107,-77,7⟩
    let Q : Mark ℤ := ⟨-11423,33543,-42766,2052⟩
    let R : Mark ℤ := ⟨-2,4,-17,1⟩
    On (-4857) P ∧ On (-4857) Q ∧ On (-4857) R ∧ Aligned P Q R ∧
      IsCoprime P.den Q.den := by
  dsimp [On,Aligned]
  refine ⟨by norm_num,by norm_num,by norm_num,⟨by norm_num,by norm_num,by norm_num⟩,?_⟩
  exact ⟨-293,1,by norm_num⟩

end ThreeCubesResearch.HardQuadraticPellSecant
