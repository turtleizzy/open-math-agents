import PairSumFibers
import Mathlib.Tactic.FieldSimp

/-! An integral change of variables preserves the prescribed pair sum
and generates infinitely many targets with isomorphic rational fibers. -/

namespace ThreeCubesResearch.PairSumTwist

open Polynomial PairSumFibers

abbrev Fiber {R : Type*} [CommRing R] (n d : R) : Prop :=
  ∃ x z : R, x^3+(d-x)^3+z^3=n

def parameter {R : Type*} [CommRing R] (s : R) := 4*s^3+6*s^2+3*s

def target {R : Type*} [CommRing R] (n d s : R) :=
  n+(4*n-d^3)*parameter s*(parameter s+1)

private theorem change_variables {R : Type*} [CommRing R] (n d s x z : R) :
    let t := 2*s+1
    let v := t^3*x-parameter s*d
    v^3+(d-v)^3+(t^2*z)^3-target n d s =
      t^6*(x^3+(d-x)^3+z^3-n) := by
  dsimp [target,parameter]
  ring

theorem transfer {R : Type*} [CommRing R] {n d : R} (s : R) (h : Fiber n d) :
    Fiber (target n d s) d := by
  obtain ⟨x,z,h⟩ := h
  refine ⟨(2*s+1)^3*x-parameter s*d,(2*s+1)^2*z,?_⟩
  exact sub_eq_zero.mp (by simpa only [h,sub_self,mul_zero] using change_variables n d s x z)

theorem rational_iff (n d s : ℚ) (ht : 2*s+1≠0) :
    Fiber (target n d s) d ↔ Fiber n d := by
  refine ⟨?_, transfer s⟩
  rintro ⟨v,w,h⟩
  let x := (v+parameter s*d)/(2*s+1)^3
  let z := w/(2*s+1)^2
  have xv : (2*s+1)^3*x-parameter s*d=v := by dsimp [x]; field_simp; ring
  have zw : (2*s+1)^2*z=w := by dsimp [z]; field_simp
  have eqn := change_variables n d s x z
  dsimp only at eqn
  rw [xv,zw,h,sub_self] at eqn
  exact ⟨x,z,sub_eq_zero.mp ((mul_eq_zero.mp eqn.symm).resolve_left (pow_ne_zero 6 ht))⟩

private theorem lift_good {p : ℕ} [Fact p.Prime] (hp : 5≤p) (n d : ℤ) (hd : (d:ZMod p)≠0) :
    Fiber (n:ℤ_[p]) (d:ℤ_[p]) := by
  obtain ⟨x,z,e,h⟩ := good_reduction hp (n:ZMod p) (d:ZMod p) hd
  exact lift_fiber n d x z e h

private theorem one_two : Fiber (114:ℤ_[2]) 1 := by
  simpa using lift_fiber (p:=2) 114 1 0 1 (by decide) (by decide)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem ten_five : Fiber (114:ℤ_[5]) 10 := by
  simpa using lift_fiber (p:=5) 114 10 0 (-1) (by decide) (by decide)

private theorem ten_two : Fiber (114:ℤ_[2]) 10 := by
  let f : ℤ[X] := X^3-C 17
  obtain ⟨z,h,_⟩ := hensel_simple (p:=2) f 1
    (by simp [f]; decide) (by simp [f,derivative_sub]; decide)
  have ez : z^3=(17:ℤ_[2]) := sub_eq_zero.mp (by
    simpa [f,show aeval z (17:ℤ[X])=17 from map_ofNat _ _] using h)
  exact ⟨5,-2*z,by linear_combination -8*ez⟩

theorem at_one (p : ℕ) [Fact p.Prime] : Fiber (114:ℤ_[p]) 1 := by
  have hp : p.Prime := Fact.out
  by_cases e : p=2
  · subst p
    exact one_two
  by_cases e : p=3
  · subst p
    obtain ⟨z,h⟩ := three_lift 107 (-1) (by decide) (by decide)
    exact ⟨-1,z,by norm_num at h ⊢; linear_combination h⟩
  have h5 : 5≤p := by by_contra! h; interval_cases p <;> norm_num at *
  exact_mod_cast lift_good h5 114 1 (by simp)

theorem at_ten (p : ℕ) [Fact p.Prime] : Fiber (114:ℤ_[p]) 10 := by
  have hp : p.Prime := Fact.out
  by_cases e : p=2
  · subst p
    exact ten_two
  by_cases e : p=3
  · subst p
    obtain ⟨z,h⟩ := three_lift (-1216) (-1) (by decide) (by decide)
    exact ⟨-1,z,by linear_combination h⟩
  by_cases e : p=5
  · subst p
    exact ten_five
  have h5 : 5≤p := by by_contra! h; interval_cases p <;> norm_num at *
  have hd : (10:ZMod p)≠0 := by
    intro h
    have hdv : p∣10 := (CharP.cast_eq_zero_iff (ZMod p) p 10).mp (by simpa using h)
    have hmul : p∣2*5 := hdv
    rcases hp.dvd_mul.mp hmul with h2|h5'
    · have := Nat.le_of_dvd (by decide : 0<2) h2; omega
    · have := Nat.le_of_dvd (by decide : 0<5) h5'; omega
  exact_mod_cast lift_good h5 114 10 (by simpa using hd)

theorem local_family (p : ℕ) [Fact p.Prime] (d s : ℤ) (hd : d=1 ∨ d=10) :
    Fiber ((target 114 d s:ℤ):ℤ_[p]) (d:ℤ_[p]) := by
  have h : Fiber (114:ℤ_[p]) (d:ℤ_[p]) := by
    rcases hd with rfl|rfl
    · simpa using at_one p
    · simpa using at_ten p
  convert transfer (s:ℤ_[p]) h using 1
  norm_num [target,parameter]

theorem mordell_one {x z : ℚ} (h : x^3+(1-x)^3+z^3=114) :
    (36*(2*x-1))^2=(-12*z)^3+196560 := by linear_combination 1728*h

theorem mordell_ten {x z : ℚ} (h : x^3+(10-x)^3+z^3=114) :
    (225*(x-5)/2)^2=(-15*z/2)^3-57375 := by linear_combination (3375/8)*h

end ThreeCubesResearch.PairSumTwist
