import Dec30VTBalance

/-! An orientation independent of the level and of the step chosen for the Pell walk. -/
namespace ThreeCubesResearch.VT.Index

open NX.Toric PellGrid

set_option maxHeartbeats 2400000

variable {a b c d g h n u v : ℤ} {P : Test}

def Narrow (c d : ℤ) :=
  ∀ u v : ℤ, u<0 → 0<v → v*d=u*c → |c| ≤ (-u)*v^3

namespace Space

theorem split (r : Mixed n a b c d) (ga : g∣a) (gd : g∣d) (hc : h∣c) (hd : h∣d) :
    |g|^4 ≤ |d| *a^2 ∨ |h|^4 ≤ |d| *c^2 := by
  obtain ⟨x,_,z⟩ := r.row.nz r.dn
  have q := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (mul_ne_zero r.dn x) z))
    ((dvd_abs ..).mpr (joint r.row r.pr ga gd hc hd))
  rw [abs_mul,abs_mul] at q
  have k := pow_le_pow_left₀ (sq_nonneg _) q 2
  rw [mul_pow (|d| * |a|) |c| 2,mul_pow |d| |a| 2,sq_abs a,sq_abs c] at k
  have m : |g|^4* |h|^4 ≤ |d| *a^2*(|d| *c^2) := by
    rw [←mul_pow,←abs_mul,show |g*h|^4=(|g*h|^2)^2 by ring,sq_abs]
    linear_combination k
  by_contra! l
  have t : 0< |h|^4 := lt_of_le_of_lt (by positivity) l.2
  exact (not_lt.mpr m) ((mul_le_mul_of_nonneg_left l.2.le (by positivity)).trans_lt
    (mul_lt_mul_of_pos_right l.1 t))

theorem project (cn : c≠0) (un : u<0) (vp : 0<v)
    (m : v*d=u*c) (r : g=d*Int.gcdA d c+c*Int.gcdB d c) :
    |c| ≤ |g| *v ∧ |d| ≤ |g| *(-u) := by
  have x : c∣g*v := ⟨u*Int.gcdA d c+v*Int.gcdB d c,by
    linear_combination v*r+Int.gcdA d c*m⟩
  have y : d∣g*u := ⟨u*Int.gcdA d c+v*Int.gcdB d c,by
    linear_combination u*r-Int.gcdB d c*m⟩
  have q : g≠0 := by
    intro z
    rw [z,zero_mul] at x
    have k : (Int.gcd d c:ℤ)=0 := by rw [Int.gcd_eq_gcd_ab,←r,z]
    have h : (Int.gcd d c:ℤ)∣c := Int.gcd_dvd_right _ _
    rw [k,zero_dvd_iff] at h
    exact cn h
  have s := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero q vp.ne')) ((abs_dvd_abs ..).mpr x)
  have t := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero q un.ne)) ((abs_dvd_abs ..).mpr y)
  rw [abs_mul,abs_of_pos vp] at s
  rw [abs_mul,abs_of_neg un] at t
  exact ⟨s,t⟩

theorem choose (cn : c≠0) (q : |(Int.gcd d c:ℤ)|^4 ≤ |d| *c^2) :
    Narrow c d := by
  intro u v un vp e
  let h := (Int.gcd d c:ℤ)
  have hp : 0< |h| := by
    apply abs_pos.mpr
    intro z
    have i : h∣c := Int.gcd_dvd_right _ _
    rw [z,zero_dvd_iff] at i
    exact cn i
  obtain ⟨x,y⟩ := project cn un vp e (show h=_ from Int.gcd_eq_gcd_ab d c)
  apply le_of_mul_le_mul_left _ (pow_pos hp 4)
  calc
    _ ≤ (|d| *c^2)* |c| := by gcongr
    _ = |d| * |c|^3 := by rw [pow_succ |c| 2,sq_abs,mul_assoc]
    _ ≤ (|h| *(-u))*(|h| *v)^3 := by gcongr;exact (abs_nonneg _).trans y
    _ = _ := by ring

end Space

theorem narrow (r : Mixed n a b c d) : Narrow a d ∨ Narrow c d := by
  obtain ⟨x,_,z⟩ := r.row.nz r.dn
  rcases Space.split r (Int.gcd_dvd_right d a) (Int.gcd_dvd_left d a)
    (Int.gcd_dvd_right d c) (Int.gcd_dvd_left d c) with t|t
  · exact Or.inl (Space.choose x t)
  exact Or.inr (Space.choose z t)

theorem narrow_small (s : Seed n P) (j : ℕ)
    (k : Narrow (point s j).c (point s j).d) : Small s j := by
  have l := k s.u s.v s.neg s.pos (frame s j)
  have p : 0 < -s.u := neg_pos.mpr s.neg
  have v := s.pos
  have g : (-s.u)*s.v < ell s.u s.v := by
    have a : (-s.u)^2 ≤ (-s.u)^3 := by gcongr; omega
    have b : s.v^2 ≤ s.v^3 := by gcongr; omega
    unfold ell
    nlinarith only [a,b,sq_nonneg (s.v+s.u),sq_pos_of_pos p]
  have y := abs_pos.mpr (mul_ne_zero s.nz s.kn)
  have z := s.signs.1
  unfold Small radius
  rw [mul_assoc _ n s.K,abs_mul,abs_of_pos (show 0<ell s.u s.v*s.v^2 by positivity)]
  apply l.trans_lt
  calc
    _ = (-s.u*s.v)*s.v^2 := by ring
    _ < ell s.u s.v*s.v^2 := mul_lt_mul_of_pos_right g (by positivity)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) y

#print axioms narrow
#print axioms narrow_small

end ThreeCubesResearch.VT.Index
