import Dec27FourChords
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith

/-! Integrality of a rational triple from the first three power sums. -/

namespace ThreeCubesResearch.FourChords

private theorem monic {x : ℚ} {a b c : ℤ}
    (h : x^3=(a:ℚ)*x^2+(b:ℚ)*x+c) : ∃ u : ℤ, x=u := by
  have hp : 0<(x.den:ℚ) := by exact_mod_cast x.den_pos
  let A : ℤ := a*x.num^2+b*x.num*x.den+c*(x.den:ℤ)^2
  have h' : x^3=Rat.divInt A ((x.den:ℤ)^2) := by
    rw [Rat.divInt_eq_div]
    unfold A
    push_cast
    rw [eq_div_iff (pow_ne_zero 2 hp.ne'),←Rat.mul_den_eq_num]
    linear_combination (x.den:ℚ)^2*h
  have hd := Rat.den_dvd A ((x.den:ℤ)^2)
  rw [←h',Rat.den_pow] at hd
  have hle := Nat.le_of_dvd (pow_pos x.den_pos 2)
    (show x.den^3∣x.den^2 by exact_mod_cast hd)
  rw [pow_succ] at hle
  have hs : x.den≤1 :=
    le_of_mul_le_mul_left (hle.trans_eq (mul_one _).symm) (pow_pos x.den_pos 2)
  have he : x.den=1 := by have := x.den_pos;omega
  exact ⟨x.num,((Rat.den_eq_one_iff x).mp he).symm⟩

theorem power_sums_left {x y z : ℚ} {s t n : ℤ}
    (hs : x+y+z=s) (ht : x^2+y^2+z^2=t) (hn : x^3+y^3+z^3=n) :
    ∃ a : ℤ, x=a := by
  let a := 6*s
  let b := -18*(s^2-t)
  let c := 36*(s^3-3*s*t+2*n)
  have h : (6*x)^3=(a:ℚ)*(6*x)^2+(b:ℚ)*(6*x)+c := by
    unfold a b c
    push_cast
    rw [←hs,←ht,←hn]
    ring
  obtain ⟨u,hu⟩ := monic h
  rw [hu] at h
  have e : u^3=a*u^2+b*u+c := by exact_mod_cast h
  have hd : 6 ∣ u^3 := by
    rw [e]
    refine ⟨s*u^2-3*(s^2-t)*u+6*(s^3-3*s*t+2*n),?_⟩
    unfold a b c
    ring
  have d2 := Int.prime_two.dvd_of_dvd_pow (show 2∣u^3 by omega)
  have d3 := Int.prime_three.dvd_of_dvd_pow (show 3∣u^3 by omega)
  obtain ⟨r,hr⟩ : 6 ∣ u := by omega
  refine ⟨r,?_⟩
  rw [hr] at hu
  push_cast at hu
  linarith

theorem power_sums {x y z : ℚ} {s t n : ℤ}
    (hs : x+y+z=s) (ht : x^2+y^2+z^2=t) (hn : x^3+y^3+z^3=n) :
    ∃ a b c : ℤ, x=a ∧ y=b ∧ z=c := by
  obtain ⟨a,ha⟩ := power_sums_left hs ht hn
  obtain ⟨b,hb⟩ := power_sums_left (x:=y) (y:=z) (z:=x) (s:=s) (t:=t) (n:=n)
    (by linear_combination hs) (by linear_combination ht) (by linear_combination hn)
  obtain ⟨c,hc⟩ := power_sums_left (x:=z) (y:=x) (z:=y) (s:=s) (t:=t) (n:=n)
    (by linear_combination hs) (by linear_combination ht) (by linear_combination hn)
  exact ⟨a,b,c,ha,hb,hc⟩

#print axioms power_sums
end ThreeCubesResearch.FourChords
