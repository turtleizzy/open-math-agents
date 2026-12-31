import Dec30VTWalk
import Dec30VTAvoid

/-! Noncube residues on the quadratic factor in the degree forty-two family. -/
namespace ThreeCubesResearch.VT.Ban

open CubeDetect

set_option maxHeartbeats 2100000

variable {p : ℕ} {a b c n x y z : ℤ}

theorem three : Noncube 3 := by
  intro t h
  have e : t.num^3=3 := by
    simpa only [Rat.num_pow,Rat.num_intCast] using congrArg Rat.num h
  have s := (show Odd 3 by decide).strictMono_pow (R:=ℤ)
  have l := s.lt_iff_lt.mp (show (1:ℤ)^3<t.num^3 by omega)
  have u := s.lt_iff_lt.mp (show t.num^3<(2:ℤ)^3 by omega)
  omega

theorem neg_three : Noncube (-3) := by
  intro t h
  apply three (-t)
  push_cast at h ⊢
  linear_combination -h

theorem local_cube (l : Pair p a b c) (i : Nat.Prime p)
    (k : Path a b c (x^3) (y^3) (z^3)) (e : x^3+y^3+z^3=n) :
    ∃ r : ZMod p, r^3=n := by
  have v {f : ℤ} (d : (p:ℤ)∣n-f^3) : ∃ r : ZMod p, r^3=n :=
    ⟨f,by rw [←Int.cast_pow,ZMod.intCast_eq_intCast_iff];exact Int.modEq_of_dvd d⟩
  rcases k.keep l (Nat.prime_iff_prime_int.mp i) with i|i|i
  · apply v (f:=z)
    rw [←e,add_sub_cancel_right]
    exact dvd_add i.1 i.2
  · apply v (f:=x)
    rw [show n-x^3=y^3+z^3 by linarith]
    exact dvd_add i.1 i.2
  apply v (f:=y)
  rw [show n-y^3=z^3+x^3 by linarith]
  exact dvd_add i.1 i.2

theorem zeta (r : Nat.Prime p) (u : 3∣p-1) :
    ∃ z : ZMod p, z^3=1 ∧ z^2+z+1=0 := by
  let : Fact p.Prime := ⟨r⟩
  let : NeZero (p-1) := ⟨Nat.sub_ne_zero_of_lt r.one_lt⟩
  obtain ⟨g,v⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at v
  have l : IsPrimitiveRoot (g:ZMod p) (p-1) :=
    IsPrimitiveRoot.coe_units_iff.mpr (v ▸ IsPrimitiveRoot.orderOf g)
  obtain ⟨k,h⟩ := u
  let z := (g:ZMod p)^k
  have b : z^3=1 := by unfold z;rw [←pow_mul,mul_comm,←h,l.pow_eq_one]
  have q : z≠1 := by
    intro w
    have i := r.one_lt
    have := Nat.le_of_dvd (by omega : 0<k) (l.dvd_of_pow_eq_one _ w)
    omega
  refine ⟨z,b,?_⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr q)
  linear_combination b

theorem forbidden (h : Detect 3 3 p) :
    ∃ t : ZMod p, t^2-t+1=0 ∧ ∀ u : ZMod p, u^3≠3*t := by
  let : Fact p.Prime := ⟨h.1⟩
  obtain ⟨z,a,b⟩ := zeta h.1 h.2.1
  have d : ∀ x : ZMod p, x^3≠3 := by simpa using h.2.2
  by_cases s : ∀ x : ZMod p, x^3≠3*(-z)
  · exact ⟨-z,by linear_combination b,s⟩
  push Not at s
  obtain ⟨x,e⟩ := s
  refine ⟨-z^2,by linear_combination b+z*a,?_⟩
  intro y l
  have w : (x*y)^3=3^2 := by
    rw [mul_pow,e,l]
    linear_combination 9*a
  have f : (3:ZMod p)≠0 := by intro n;exact d 0 (by simp [n])
  apply d (3/(x*y))
  rw [div_pow,w,div_eq_iff (pow_ne_zero 2 f)]
  ring

#print axioms local_cube
#print axioms forbidden

end ThreeCubesResearch.VT.Ban
