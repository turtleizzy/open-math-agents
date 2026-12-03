import Mathlib

/-! Positive three-cube representations with common denominator O(n^(5/3)). -/
namespace ThreeCubesResearch.PositiveRoundedRichmond

variable {R : Type*} [CommRing R]
def H (n g c b : R) := b^2+9*n*c^2*g
def D (n g c a b : R) := 3*a*c*H n g c b
def U (n g c a b : R) := 9*a*n*c^2*(b+3*c*g^2)
def V (n g c b : R) := 27*n*c^3*g^3-b^3
def W (n c a : R) := 9*n*a^3*c^3

theorem identity (n g a : R) :
    let c := 3*g-2*a
    let b := 3*n-6*g^3+6*a*g^2-a^3
    let u := U n g c a b
    let v := V n g c b
    let w := W n c a
    (u-v)^3+(v+w-u)^3+(u-w)^3=n*(D n g c a b)^3 := by
  dsimp [U,V,W,D,H]
  ring

private theorem chamber (n g c a b : ℚ) (hg : 0<g) (hc : 0<c) (hb : 0<b)
    (hn : g^3≤9*n) (ha₁ : 7/5*g≤a) (ha₂ : a≤3/2*g) (hb₂ : b≤c*g^2/2) :
    0<U n g c a b-V n g c b ∧ 0<V n g c b+W n c a-U n g c a b ∧ 0<U n g c a b-W n c a := by
  have hn₀ : 0<n := by linarith [pow_pos hg 3]
  have ha : 0<a := by linarith
  have ag : 0<a-g := by linarith
  have a₂ : a^2≤(3/2*g)^2 := by gcongr
  have a₃ : (7/5*g)^3≤a^3 := by gcongr
  have ab : a*b≤(3/2*g)*(c*g^2/2) := by gcongr
  have ag₂ : a*(3*c*g^2)≤(3/2*g)*(3*c*g^2) := by gcongr
  have ac₃ : c*(7/5*g)^3≤c*a^3 := by gcongr
  have k : c*g^3/3 < 3*c*g^3-a*b-3*a*c*g^2+a^3*c := by
    nlinarith only [ab,ag₂,ac₃,mul_pos hc (pow_pos hg 3)]
  have b₃ : b^3≤(c*g^2/2)^3 := by gcongr
  have nk := mul_lt_mul_of_pos_left k (show 0<9*n*c^2 by positivity)
  have ng := mul_le_mul_of_nonneg_right hn (show 0≤c^3*g^3/3 by positivity)
  have za : 0<3*g^2-a^2 := by nlinarith [sq_pos_of_pos hg]
  unfold U V W
  refine ⟨?_,?_,?_⟩
  · nlinarith only [mul_pos (show 0<27*n*c^3*g^2 by positivity) ag,
      (show 0<9*a*n*c^2*b by positivity),(show 0<b^3 by positivity)]
  · nlinarith only [nk,ng,b₃,(show 0<c^3*g^6 by positivity)]
  · nlinarith only [mul_pos (show 0<9*a*n*c^3 by positivity) za,
     (show 0<9*a*n*c^2*b by positivity)]

private theorem rounded (m r : ℤ) (hr : 1000≤r) (h₁ : r^3≤ m) (h₂ : m<(r+1)^3) :
    let a := 3*r-12
    let b := 3*(m-r^3)+36*r^2-1296*r+1728
    let u := U m (2*r) 24 a b
    let v := V m (2*r) 24 b
    let w := W m 24 a
    let d := D m (2*r) 24 a b
    0<u-v ∧ 0<v+w-u ∧ 0<u-w ∧ 0<d ∧ d≤5000000*r^5 ∧
    (u-v)^3+(v+w-u)^3+(u-w)^3 = m*d^3 := by
  let a := 3*r-12
  let b := 3*(m-r^3)+36*r^2-1296*r+1728
  change 0<U m (2*r) 24 a b-V m (2*r) 24 b ∧ _
  have rr : 0<r := by omega
  have ha : 0<a := by dsimp [a]; omega
  have ha₂ : a≤3*r := by dsimp [a]; omega
  have ee : m-r^3≤4*r^2 := by nlinarith [mul_nonneg (show 0≤r-4 by omega) (show 0≤r by omega)]
  have hb : 0<b := by dsimp [b]; nlinarith [mul_nonneg (show 0≤r-36 by omega) (show 0≤r by omega)]
  have hb₂ : b≤48*r^2 := by dsimp [b]; omega
  have hm : m≤2*r^3 := by nlinarith [mul_nonneg (show 0≤r-4 by omega) (sq_nonneg r)]
  have hm₀ : 0< m := lt_of_lt_of_le (pow_pos rr _) h₁
  have hrQ : (1000:ℚ)≤r := by exact_mod_cast hr
  have pp := chamber (m:ℚ) (2*(r:ℚ)) 24 (a:ℚ) (b:ℚ) (by positivity) (by norm_num)
    (by exact_mod_cast hb) (by exact_mod_cast (show (2*r)^3≤9*m by nlinarith))
    (by dsimp [a]; push_cast; norm_num; linarith)
    (by dsimp [a]; push_cast; norm_num; linarith)
    (by have h : (b:ℚ)≤48*(r:ℚ)^2 := by exact_mod_cast hb₂
        nlinarith)
  have pz : 0<U m (2*r) 24 a b-V m (2*r) 24 b ∧
      0<V m (2*r) 24 b+W m 24 a-U m (2*r) 24 a b ∧ 0<U m (2*r) 24 a b-W m 24 a := by
    dsimp [U,V,W] at pp ⊢
    exact_mod_cast pp
  refine ⟨pz.1,pz.2.1,pz.2.2,?_,?_,?_⟩
  · dsimp [D,H]
    positivity
  · have hs : b^2≤(48*r^2)^2 := by gcongr
    have ht : m*(2*r)≤(2*r^3)*(2*r) := by gcongr
    have hH : H m (2*r) 24 b≤23040*r^4 := by dsimp [H]; nlinarith only [hs,ht]
    have hd : 3*a*24*H m (2*r) 24 b ≤3*(3*r)*24*(23040*r^4) := by
      have : 0≤H m (2*r) 24 b := by dsimp [H]; positivity
      gcongr
    dsimp [D]
    nlinarith only [hd,pow_pos rr 5]
  · have id := identity m (2*r) a
    have hc : 3*(2*r)-2*a=24 := by dsimp [a]; ring
    have hB : 3*m-6*(2*r)^3+6*a*(2*r)^2-a^3=b := by dsimp [a,b]; ring
    simpa only [hc,hB] using id

/-- A single shared positive integer denominator with D³ ≤ 10⁷⁵ n⁵, for every positive integer n. -/
theorem positive_bounded_common_denominator (n : ℕ) (hn : 0<n) :
    ∃ x y z d : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ 0<d ∧ x^3+y^3+z^3=(n:ℤ)*d^3 ∧
      d^3≤10^75*(n:ℤ)^5 := by
  let m := 1000^3*n
  let r := Nat.nthRoot 3 m
  have h₁ : r^3≤ m := Nat.pow_nthRoot_le (Or.inl (by decide : 3≠0))
  have h₂ : m<(r+1)^3 := Nat.lt_pow_nthRoot_add_one (by decide) _
  have hr : 1000≤r := (Nat.le_nthRoot_iff (by decide : 3≠0)).2 (by dsimp [m]; omega)
  obtain ⟨px,py,pz,pd,bd,id⟩ := rounded (m:ℤ) (r:ℤ) (by exact_mod_cast hr) (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  refine ⟨_,_,_,_,px,py,pz,mul_pos (by norm_num : (0:ℤ)<1000) pd,?_,?_⟩
  · rw [id]
    dsimp [m]
    ring
  · have bd₃ := pow_le_pow_left₀ pd.le bd 3
    have h₁Z : (r:ℤ)^3≤(1000:ℤ)^3*n := by exact_mod_cast h₁
    have bd₅ := pow_le_pow_left₀ (show (0:ℤ)≤(r:ℤ)^3 by positivity) h₁Z 5
    nlinarith only [bd₃,bd₅,(show (0:ℤ)≤(n:ℤ)^5 by positivity)]

#print axioms identity
#print axioms chamber
#print axioms rounded
#print axioms positive_bounded_common_denominator
end ThreeCubesResearch.PositiveRoundedRichmond
