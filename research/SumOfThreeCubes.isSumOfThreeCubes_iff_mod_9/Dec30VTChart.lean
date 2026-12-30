import Dec30VTPrice

/-! An explicit quartic map for each nonzero signed level and each nonzero auxiliary integer. -/
namespace ThreeCubesResearch.VT

open NX.Toric WT

set_option maxHeartbeats 1900000

namespace Ordinary

def a (n r : ℤ) := 1+16*(r*n)^3
def b (n r : ℤ) := 1-128*(r*n)^3
def s (n r : ℤ) := 36*r^3*n^2
def l (n r : ℤ) := 72*r^3*n*(2*a n r+b n r)
def k (n r : ℤ) := 36*r^2*n

variable {n r : ℤ} (hn : n≠0) (hr : r≠0)

include hn hr

theorem power : 1 ≤ |(r*n)^3| :=
  Int.one_le_abs (pow_ne_zero 3 (mul_ne_zero hr hn))

theorem far : 1 < |b n r| := by
  have i := power hn hr
  unfold b
  rcases le_total 0 ((r*n)^3) with h|h
  · rw [abs_of_nonneg h] at i
    exact lt_of_le_of_lt (by omega : (1:ℤ)≤-(1-128*(r*n)^3)-1) (by
      have := neg_le_abs (1-128*(r*n)^3); omega)
  rw [abs_of_nonpos h] at i
  exact lt_of_lt_of_le (by omega : (1:ℤ)<1-128*(r*n)^3) (le_abs_self _)

theorem high : 1 < |k n r| := by
  have i := Int.one_le_abs (mul_ne_zero (pow_ne_zero 2 hr) hn)
  rw [k,mul_assoc,abs_mul,abs_of_pos (by norm_num : (0:ℤ)<36)]
  omega

def chart : Chart n where
  a := a n r
  b := b n r
  s := s n r
  l := l n r
  k := k n r
  level := hn
  gap := by unfold a b s;ring
  root := by unfold l s;ring
  scale := by unfold k s a b;ring
  turn := ⟨36*r^3*(2*a n r+b n r)^2,by unfold s l;ring⟩
  mult := ⟨2*r*(2*a n r+b n r),by unfold k l;ring⟩
  back := ⟨4*r*n,by unfold k s;ring⟩
  base := ⟨128*r^3*n^2,1,by unfold b;ring⟩
  big := far hn hr
  large := high hn hr

theorem determinant : (chart hn hr).disc =
    -9*r^3*n*b n r*(16*(a n r)^2+7*a n r*b n r+(b n r)^2) := by
  unfold Chart.disc chart l s a b
  dsimp
  ring

theorem discriminant : 0 < (chart hn hr).disc := by
  have i := power hn hr
  have z : 0 < -(r*n)*b n r := by
    rcases lt_or_gt_of_ne (mul_ne_zero hr hn) with h|h
    · exact mul_pos (neg_pos.mpr h) (by
        have y : (r*n)^3 < 0 := by
          rw [pow_succ];exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h.ne) h
        unfold b;omega)
    have y : 0 < (r*n)^3 := by positivity
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos h) (by unfold b;omega)
  have g : b n r ≠ 0 := right_ne_zero_of_mul (ne_of_gt z)
  have y : 0 < 16*(a n r)^2+7*a n r*b n r+(b n r)^2 := by
    nlinarith [sq_nonneg (32*a n r+7*b n r),sq_pos_of_ne_zero g]
  rw [determinant hn hr,show -9*r^3*n*b n r=9*r^2*(-(r*n)*b n r) by ring]
  exact mul_pos (mul_pos (by positivity) z) y

theorem coefficient : 361*(b n r).natAbs*r.natAbs^3 ≤ (k n r).natAbs^3 := by
  have i := power hn hr
  have h : |b n r| ≤ 129 * |(r*n)^3| := by
    have h := abs_sub (1:ℤ) (128*(r*n)^3)
    rw [abs_one,abs_mul,abs_of_pos (by norm_num : (0:ℤ)<128)] at h
    unfold b;omega
  have j : (361:ℤ) * |b n r| * |r|^3 ≤ |k n r|^3 := by
    rw [abs_pow,abs_mul] at h
    calc
      _ ≤ 361*(129*(|r| * |n|)^3)*|r|^3 := by gcongr
      _ ≤ 46656*(|r| * |n|)^3*|r|^3 := by
        rw [←mul_assoc 361]
        gcongr
        norm_num
      _ = _ := by unfold k;rw [abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℤ)<36)];ring
  rw [←Int.natCast_natAbs,←Int.natCast_natAbs,←Int.natCast_natAbs] at j
  exact_mod_cast j

variable {U V : ℤ}

theorem savings (h : (chart hn hr).Ready U V) :
    361*r.natAbs^3 * volume ((chart hn hr).A U V*((chart hn hr).B U V)^2)^2 ≤
      ((chart hn hr).C U V).natAbs := by
  let p := chart hn hr
  have g : 0 < p.b.natAbs := Int.natAbs_pos.mpr
    (by intro e;have i := p.big;simp [e] at i)
  apply Nat.le_of_mul_le_mul_left _ g
  have q : p.b.natAbs*(361*r.natAbs^3) ≤ p.k.natAbs^3 := by
    rw [show p.b.natAbs*(361*r.natAbs^3)=361*p.b.natAbs*r.natAbs^3 by ring]
    exact coefficient hn hr
  rw [←mul_assoc]
  exact (Nat.mul_le_mul_right _ q).trans h.bound

#print axioms discriminant
#print axioms savings

end Ordinary

end ThreeCubesResearch.VT
