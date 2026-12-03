import TotalSumFiniteCubic
import TotalSumLocalSeeds

/-! Every integral total-sum plane has a point over ℤ_p for p≥11. -/
namespace ThreeCubesResearch.TotalSumGoodPlaces
open Polynomial TotalSumSpectralStrip TotalSumLocalSeeds

private theorem smooth_of_regular {F : Type*} [Field F] {s n x y z : F}
    (sum : x+y+z=s) (value : x^3+y^3+z^3=n)
    (one : s^3≠n) (nine : s^3≠9*n) : x^2≠z^2 ∨ y^2≠z^2 := by
  by_contra! sing
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sing.1 with X|X <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sing.2 with Y|Y
  · apply nine;rw [←sum,←value,X,Y];ring
  all_goals apply one;rw [←sum,←value,X,Y];ring

private theorem smooth_regular {p : ℕ} [Fact p.Prime] (hp : 11≤p) (s n : ZMod p)
    (one : s^3≠n) (nine : s^3≠9*n) (two : (2:ZMod p)≠0) (three : (3:ZMod p)≠0) :
    smooth p s n := by
  let k := (s^3-n)/3
  have sk : s^3-n=3*k := by dsimp [k];field_simp
  have kn : k≠0 := div_ne_zero (sub_ne_zero.mpr one) three
  have four : (4:ZMod p)≠0 := by rw [show (4:ZMod p)=2^2 by ring];exact pow_ne_zero _ two
  let f : (ZMod p)[X] := (1-C (2*s)*X)^2-C (4*k)*X^3
  have degree : f.natDegree=3 := by
    dsimp [f];compute_degree <;> simp [four,kn]
  obtain ⟨t,tn,Y,Yv⟩ := TotalSumFiniteCubic.cubic_square hp f degree
  have Ye : Y^2=(1-2*s*t)^2-4*k*t^3 := by simpa [f,sq] using Yv.symm
  let den := 2*t
  have dn : den≠0 := mul_ne_zero two tn
  let x := (2*s*t-2)/den
  let y := (1-Y)/den
  let z := (1+Y)/den
  have sum : x+y+z=s := by dsimp [x,y,z,den];field_simp;ring
  have num : (2*s*t-2)^3+(1-Y)^3+(1+Y)^3=den^3*n := by
    dsimp [den]
    linear_combination 6*Ye+8*t^3*sk
  have val : x^3+y^3+z^3=n := by
    dsimp [x,y,z]
    rw [div_pow,div_pow,div_pow,←add_div,←add_div,num]
    field_simp
  have zE : s-x-y=z := by linear_combination -sum
  exact ⟨x,y,by simpa [cubic,zE] using val,by simpa [zE] using smooth_of_regular sum val one nine⟩

theorem finite {p : ℕ} [Fact p.Prime] (hp : 11≤p) (s n : ZMod p) : smooth p s n := by
  have nz (a : ℕ) (pos : 0<a) (low : a<p) : (a:ZMod p)≠0 := by
    intro h;exact (Nat.not_dvd_of_pos_of_lt pos low) ((ZMod.natCast_eq_zero_iff a p).mp h)
  have two : (2:ZMod p)≠0 := nz 2 (by decide) (by omega)
  have three : (3:ZMod p)≠0 := nz 3 (by decide) (by omega)
  have nine : (9:ZMod p)≠0 := nz 9 (by decide) (by omega)
  by_cases one : s^3=n
  · subst n
    by_cases z : s=0
    · subst s;exact ⟨1,-1,by unfold cubic;ring,Or.inl (by simp)⟩
    · exact ⟨s,0,by simp [cubic],Or.inl (by simp [z])⟩
  by_cases crit : s^3=9*n
  · let t := s/3
    have se : s=3*t := by dsimp [t];field_simp
    have ne : n=3*t^3 := mul_left_cancel₀ nine (by rw [←crit,se];ring)
    have tn : t≠0 := by intro z;apply one;rw [se,ne,z];ring
    have ss : s-4*t-4*t= -5*t := by rw [se];ring
    refine ⟨4*t,4*t,?_,Or.inl ?_⟩
    · rw [cubic,ss,ne];ring
    · rw [ss]
      intro e
      exact (mul_ne_zero nine (pow_ne_zero 2 tn)) (by linear_combination -e)
  exact smooth_regular hp s n one crit two three

private theorem lift_y {p : ℕ} [Fact p.Prime] (s n a b : ℤ) (three : (3:ZMod p)≠0)
    (value : cubic (s:ZMod p) a b=n) (slope : (b:ZMod p)^2≠((s:ZMod p)-a-b)^2) :
    ∃ y : ℤ_[p], cubic (s:ℤ_[p]) a y=n := by
  let f : ℤ[X] := C (a^3-n)+X^3+(C (s-a)-X)^3
  have ev : f.eval b=cubic s a b-n := by simp [f,cubic];ring
  have de : f.derivative.eval b=3*(b^2-(s-a-b)^2) := by simp [f,derivative_pow,derivative_sub];ring
  obtain ⟨t,ht,_⟩ := PairSumFibers.hensel_simple f b
    (by rw [ev];simp only [cubic,Int.cast_sub,Int.cast_add,Int.cast_pow] at value ⊢;linear_combination value)
    (by rw [de];push_cast;exact mul_ne_zero three (sub_ne_zero.mpr slope))
  exact ⟨t,by simp [f,cubic] at ht ⊢;linear_combination ht⟩

theorem lift {p : ℕ} [Fact p.Prime] (s n : ℤ) (three : (3:ZMod p)≠0)
    (res : smooth p s n) : ∃ x y : ℤ_[p], cubic (s:ℤ_[p]) x y=n := by
  obtain ⟨x,y,v,g⟩ := res
  let a : ℤ := x.val
  let b : ℤ := y.val
  have ax : (a:ZMod p)=x := by simp [a]
  have by' : (b:ZMod p)=y := by simp [b]
  rcases g with g|g
  · obtain ⟨t,e⟩ := lift_y s n b a three (by rw [ax,by'];unfold cubic at *;linear_combination v)
      (by rw [ax,by',show (s:ZMod p)-y-x=s-x-y by ring];exact g)
    exact ⟨t,b,by unfold cubic at *;linear_combination e⟩
  · obtain ⟨t,e⟩ := lift_y s n a b three (by rwa [ax,by']) (by rwa [ax,by'])
    exact ⟨a,t,e⟩

theorem padic {p : ℕ} [Fact p.Prime] (hp : 11≤p) (s n : ℤ) :
    ∃ x y : ℤ_[p], cubic (s:ℤ_[p]) x y=n := by
  have h3 : (3:ZMod p)≠0 := by
    intro h;exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3<p)) ((ZMod.natCast_eq_zero_iff 3 p).mp h)
  exact lift s n h3 (finite hp _ _)

end ThreeCubesResearch.TotalSumGoodPlaces
#print axioms ThreeCubesResearch.TotalSumGoodPlaces.finite
#print axioms ThreeCubesResearch.TotalSumGoodPlaces.lift
#print axioms ThreeCubesResearch.TotalSumGoodPlaces.padic
