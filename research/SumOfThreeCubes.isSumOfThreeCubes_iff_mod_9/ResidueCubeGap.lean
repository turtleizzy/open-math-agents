import FormalConjectures.Wikipedia.SumOfThreeCubes
import Mathlib.NumberTheory.FLT.Three
import Mathlib.Tactic

/-! A centered residue gap for primitive coordinate triples, and an exact
prime cancellation test under a height and residue bound. -/
namespace ThreeCubesResearch.ResidueCubeGap
open SumOfThreeCubes

private theorem zero_of_small {d t : ℤ} (h : d∣t) (small : t.natAbs<d.natAbs) : t=0 := by
  by_contra h0
  exact small.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr h0) (Int.natAbs_dvd_natAbs.mpr h))

theorem residue_zero {p m a b c r s t : ℤ}
    (eq : (p*a+r)^3+(p*b+s)^3+(p*c+t)^3=p^3*m)
    (small : r.natAbs^3+s.natAbs^3+t.natAbs^3<p.natAbs) :
    (r=0 ∧ s = -t) ∨ (s=0 ∧ r = -t) ∨ (t=0 ∧ r = -s) := by
  have dv : p∣r^3+s^3+t^3 :=
    ⟨p^2*(m-a^3-b^3-c^3)-3*p*(a^2*r+b^2*s+c^2*t)-3*(a*r^2+b*s^2+c*t^2),
      by linear_combination eq⟩
  have bound : (r^3+s^3+t^3).natAbs ≤ r.natAbs^3+s.natAbs^3+t.natAbs^3 := by
    calc
      _ ≤ (r^3+s^3).natAbs+(t^3).natAbs := Int.natAbs_add_le ..
      _ ≤ (r^3).natAbs+(s^3).natAbs+(t^3).natAbs :=
        Nat.add_le_add_right (Int.natAbs_add_le ..) _
      _ = _ := by simp
  have z := zero_of_small dv (bound.trans_lt small)
  have rev {v w : ℤ} (e : v^3+w^3=0) : v = -w :=
    (Odd.pow_injective (by decide : Odd 3)) (by linear_combination e)
  by_cases hr : r=0
  · exact Or.inl ⟨hr,rev (by simpa [hr] using z)⟩
  by_cases hs : s=0
  · exact Or.inr (Or.inl ⟨hs,rev (by simpa [hs] using z)⟩)
  by_cases ht : t=0
  · exact Or.inr (Or.inr ⟨ht,rev (by simpa [ht] using z)⟩)
  exact (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree r s (-t) hr hs
    (neg_ne_zero.mpr ht) (by linear_combination z)).elim

/-- The residue obstruction works at arbitrary common denominators. -/
theorem gap {p m a b c r s t : ℤ}
    (eq : (p*a+r)^3+(p*b+s)^3+(p*c+t)^3=p^3*m) (hr : r≠0) (hs : s≠0) (ht : t≠0) :
    p.natAbs ≤ r.natAbs^3+s.natAbs^3+t.natAbs^3 := by
  by_contra! small
  rcases residue_zero eq small with h|h|h
  · exact hr h.1
  · exact hs h.1
  · exact ht h.1

theorem flex_case {p : ℕ} (hp : p.Prime) (large : 3<p) {x y z m : ℤ}
    (eq : x^3+y^3+z^3=(p:ℤ)^3*m)
    (pair : (p:ℤ)∣x+y) (zero : (p:ℤ)∣z) :
    IsSumOfThreeCubes m ∨ (p^3≤(x+y).natAbs) := by
  let P : ℤ := p
  have pi : Prime P := Int.prime_iff_natAbs_prime.mpr (by simpa [P] using hp)
  have p0 : P≠0 := pi.ne_zero
  obtain ⟨c,cz⟩ := zero
  obtain ⟨k,kxy⟩ := pair
  change x+y=P*k at kxy
  change z=P*c at cz
  change x^3+y^3+z^3=P^3*m at eq
  by_cases divx : P∣x
  · obtain ⟨a,ax⟩ := divx
    have by' : y=P*(k-a) := by linear_combination kxy-ax
    left
    refine ⟨a,k-a,c,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 3 p0)
    rw [ax,by',cz] at eq
    linear_combination -eq
  by_cases trivial : x+y=0
  · left
    refine ⟨0,0,c,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 3 p0)
    rw [cz,show x= -y by omega] at eq
    linear_combination -eq
  right
  let v := x^2-x*y+y^2
  have unit : ¬P∣v := by
    intro bad
    have d3 : P∣3*x^2 := by
      obtain ⟨j,hj⟩ := bad
      exact ⟨j-k*(y-2*x),by dsimp [v] at hj; linear_combination hj-(y-2*x)*kxy⟩
    rcases pi.dvd_mul.mp d3 with three|sq
    · change (p:ℤ)∣(3:ℤ) at three
      have : p∣3 := by exact_mod_cast three
      exact (Nat.le_of_dvd (by decide : 0<3) this).not_gt large
    · exact divx (pi.dvd_of_dvd_pow sq)
  have dv : P^3∣(x+y)*v :=
    ⟨m-c^3,by dsimp [v]; rw [cz] at eq; linear_combination eq⟩
  have sumdiv : P^3∣x+y := (pi.coprime_iff_not_dvd.mpr unit).pow_left.dvd_of_dvd_mul_right dv
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr trivial) (Int.natAbs_dvd_natAbs.mpr sumdiv)
  simpa [P] using le

theorem cancellation {p : ℕ} (hp : p.Prime) (large : 3<p) {a b c r s t m : ℤ}
    (eq : ((p:ℤ)*a+r)^3+(p*b+s)^3+(p*c+t)^3=(p:ℤ)^3*m)
    (small : r.natAbs^3+s.natAbs^3+t.natAbs^3<p)
    (xy : ((p:ℤ)*a+r+(p*b+s)).natAbs<p^3)
    (xz : ((p:ℤ)*a+r+(p*c+t)).natAbs<p^3)
    (yz : ((p:ℤ)*b+s+(p*c+t)).natAbs<p^3) : IsSumOfThreeCubes m := by
  rcases residue_zero eq (by simpa using small) with ⟨hr,hs⟩|⟨hs,hr⟩|⟨ht,hr⟩
  · exact (flex_case hp large (x:=p*b+s) (y:=p*c+t) (z:=p*a+r) (by linear_combination eq)
      ⟨b+c,by rw [hs];ring⟩ ⟨a,by rw [hr];ring⟩).resolve_right yz.not_ge
  · exact (flex_case hp large (x:=p*a+r) (y:=p*c+t) (z:=p*b+s) (by linear_combination eq)
      ⟨a+c,by rw [hr];ring⟩ ⟨b,by rw [hs];ring⟩).resolve_right xz.not_ge
  · exact (flex_case hp large eq ⟨a+b,by rw [hr];ring⟩
      ⟨c,by rw [ht];ring⟩).resolve_right xy.not_ge

#print axioms gap
#print axioms cancellation
end ThreeCubesResearch.ResidueCubeGap
