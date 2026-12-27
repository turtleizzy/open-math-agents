import Dec27TriFixed
import Dec27TriReduced

/-! Exact scaling with reduced pair sums and a reduced total. -/
namespace ThreeCubesResearch.ThreeFactors
open NormGrid

variable {n s x y z i j k d a b : ℤ} {A B C : Vec ℤ}

theorem total_unit (he : i^3+j^3+k^3=n*d^3)
    (h3 : IsCoprime d 3) (hi : IsCoprime d i) (hj : IsCoprime d j)
    (hk : IsCoprime d k) : IsCoprime d (i+j+k) := by
  have u := (((h3.mul_right hi).mul_right hj).mul_right hk).add_mul_right_right (-n*d^2)
  rw [show 3*i*j*k+ -n*d^2*d=(i+j+k)*(i*j+j*k+k*i-i^2-j^2-k^2)
    by linear_combination he] at u
  exact u.of_mul_right_left

theorem row_unit (he : 3*x*y*z=s^3-n*d^3) (hs : IsCoprime d s) :
    IsCoprime d (3*x*y*z) := by
  rw [he,show s^3-n*d^3=s^3+(-n*d^2)*d by ring]
  exact hs.pow_right.add_mul_right_right _

theorem root_pair (he : 3*x*y*z=s^3-n*d^3) (hs : IsCoprime d s) :
    ∃ w, x*y ∣ n-w^3 ∧ x*y ∣ s-d*w := by
  have h : x*y ∣ n*d^3-s^3 := ⟨-3*z,by linear_combination he⟩
  have co : IsCoprime d (x*y) :=
    (row_unit he hs).of_isCoprime_of_dvd_right ⟨3*z,by ring⟩
  have cp := co.symm.pow_right (n:=3)
  obtain ⟨u,v,hv⟩ := co
  have dy : x*y ∣ s-d*(u*s) := ⟨v*s,by linear_combination -s*hv⟩
  refine ⟨u*s,?_,dy⟩
  have c := ((Int.modEq_iff_dvd.mpr dy).pow 3).dvd
  apply cp.dvd_of_dvd_mul_left
  rw [show d^3*(n-(u*s)^3)=(n*d^3-s^3)+(s^3-(d*(u*s))^3) by ring]
  exact dvd_add h c

theorem lift_scaled (hn : ReciprocalPlane.Noncube n)
    (he : 3*x*y*z=s^3-n*d^3) (hs : IsCoprime d s) (hd : d≠0) :
    ∃ a b A B C, Lift n a b s d x y z A B C := by
  have hxy : x*y≠0 := by
    intro e
    exact hd (hn.homogeneous (y:=s) (by linear_combination he-3*z*e))
  obtain ⟨w,hw,hws⟩ := root_pair he hs
  exact lift_mod hn hxy he hw hws

def Scale (n a b m L : ℤ) :=
  ∃ (D : ℕ) (s x y z : ℤ) (A B C : Vec ℤ),
    L < D ∧ 1 < D ∧ Squarefree D ∧ (D:ℤ) ≡ 1 [ZMOD m] ∧
    (∀ p : ℕ, p.Prime → p ∣ D → L < p ∧ ¬(p:ℤ) ∣ n) ∧
    IsCoprime (D:ℤ) ((s-x)*(s-y)*(s-z)) ∧ IsCoprime (D:ℤ) s ∧
    IsCoprime (D:ℤ) (3*x*y*z) ∧
    Lift n a b s D x y z A B C ∧ x+y+z=2*s

theorem fixed_scale (hn : ReciprocalPlane.Noncube n)
    (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    ∃ a b, Allowed n a ∧ Allowed n b ∧
      ∀ m L : ℤ, m≠0 → 0<L → Scale n a b m L := by
  apply choose_fixed (Scale n)
  · intro m L hm _
    have nz : n≠0 := by simpa using hn 0
    obtain ⟨D,W,big,sq,eq,hw,h,cp,rough⟩ := Pencil.every_unit_class hn ha
      (Int.natAbs_pos.mpr hm).ne' (r:=1) isCoprime_one_right (max L.natAbs 3)
    have hd : (D:ℤ)≠0 := by omega
    have ed : (D:ℤ) ≡ 1 [ZMOD m] := by
      have e : (D:ℤ) ≡ 1 [ZMOD (m.natAbs:ℤ)] :=
        (ZMod.intCast_eq_intCast_iff ..).mp (by simpa using eq)
      rw [Int.natCast_natAbs,Int.modEq_iff_dvd,abs_dvd] at e
      exact Int.modEq_iff_dvd.mpr e
    have h3 : IsCoprime (D:ℤ) 3 := by
      have q : ¬3 ∣ D := fun dv => by
        have := (rough 3 Nat.prime_three dv).1
        omega
      exact IsCoprime.symm (Int.isCoprime_iff_nat_coprime.mpr
        (by simpa using Nat.prime_three.coprime_iff_not_dvd.mpr q))
    let S := W 0+W 1+W 2
    unfold CubicPath.On at h
    rw [hw] at h
    have hs : IsCoprime (D:ℤ) S := total_unit h h3 (cp 0) (cp 1) (cp 2)
    have row : 3*(S-W 0)*(S-W 1)*(S-W 2)=S^3-n*(D:ℤ)^3 := by
      unfold S
      linear_combination -h
    obtain ⟨a,b,A,B,C,t⟩ := lift_scaled hn row hs hd
    refine ⟨a,b,t.left,t.right,D,S,_,_,_,A,B,C,by omega,by omega,sq,ed,?_,?_,
      hs,row_unit row hs,t,by unfold S;ring⟩
    · intro p pr dv
      obtain ⟨hp,r⟩ := rough p pr dv
      exact ⟨by omega,r nz⟩
    · simp only [sub_sub_cancel]
      exact ((cp 0).mul_right (cp 1)).mul_right (cp 2)
  · rintro a b M K m k hm hk ⟨D,s,x,y,z,A,B,C,h,h1,h2,e,p,rest⟩
    exact ⟨D,s,x,y,z,A,B,C,hk.trans_lt h,h1,h2,Int.ModEq.of_dvd hm e,
      fun q hq dv => ⟨hk.trans_lt (p q hq dv).1,(p q hq dv).2⟩,rest⟩

#print axioms fixed_scale
end ThreeCubesResearch.ThreeFactors
