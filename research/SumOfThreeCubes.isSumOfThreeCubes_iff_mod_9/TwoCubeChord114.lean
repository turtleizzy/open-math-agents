module

public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Secants from the center [-77:-17:148:29] to the entire plane section
u³+v³=114 have third coordinate strictly between zero and one hundred. -/

namespace ThreeCubesResearch.TwoCubeChord114

public def denominator (u v : ℚ) : ℚ := 2233*u^2+5929*u+493*v^2+289*v
public def numerator (u v : ℚ) : ℚ := 11396*u^2+2516*v^2+489288

/-- The two polar forms in the secant formula evaluated with z(P)=0. -/
public theorem chord_forms (u v : ℚ) :
    let a := ((-77:ℚ)^2*u+(-17:ℚ)^2*v-114*29^2)
    let b := (-77*u^2-17*v^2-114*29)
    a-29*b=denominator u v ∧ -148*b=numerator u v := by
  dsimp [denominator,numerator]; constructor <;> ring

public theorem chord_range {u v : ℚ} (h : u^3+v^3=114) :
    0<numerator u v/denominator u v ∧ numerator u v/denominator u v<100 := by
  have hn : 0<numerator u v := by dsimp [numerator]; positivity
  have vlarge (un : u≤0) : 9/2<v := by
    apply (show Odd 3 by decide).strictMono_pow.lt_iff_lt.mp
    have un' := (show Odd 3 by decide).strictMono_pow.monotone un
    norm_num at un' ⊢; linarith
  have ularge (vn : v≤0) : 4<u := by
    apply (show Odd 3 by decide).strictMono_pow.lt_iff_lt.mp
    have vn' := (show Odd 3 by decide).strictMono_pow.monotone vn
    norm_num at vn' ⊢; linarith
  have bound : numerator u v<100*denominator u v := by
    dsimp [numerator,denominator]
    by_cases un : u≤0
    · have vl := vlarge un
      nlinarith [sq_nonneg (u+7/5),sq_nonneg (v-9/2)]
    by_cases vn : v≤0
    · have ul := ularge vn
      nlinarith [sq_nonneg (v+1/3),sq_nonneg (u-4)]
    have large : 3<u ∨ 3<v := by
      by_contra! small
      have x := (show Odd 3 by decide).strictMono_pow.monotone small.1
      have y := (show Odd 3 by decide).strictMono_pow.monotone small.2
      norm_num at x y; linarith
    rcases large with ul|vl
    · nlinarith [sq_nonneg (u-3),sq_nonneg v]
    · nlinarith [sq_nonneg (v-3),sq_nonneg u]
  have hd : 0<denominator u v := by linarith
  exact ⟨div_pos hn hd,(div_lt_iff₀ hd).2 bound⟩

private def near (q : ℕ) : ℕ :=
  (List.range 13).foldl (fun g _ => min g ((g+q/g)/2)) 2048

private def candidate (K d : ℕ) : Bool :=
  if d=0 ∨ 4*K<d^3 ∨ (4*K-d^3)%(3*d)≠0 then false else
    let q := (4*K-d^3)/(3*d)
    let w := near q
    !decide (w^2<q ∧ q<(w+1)^2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem smallCheck : ∀ z : Fin 100, ∀ d : Fin 160,
    candidate ((114:ℤ)-(z:ℤ)^3).natAbs d.val=false := by decide +kernel

private theorem smallBound : ∀ z : Fin 100, 0<((114:ℤ)-(z:ℤ)^3).natAbs ∧
    ((114:ℤ)-(z:ℤ)^3).natAbs<1000000 := by decide +kernel

public theorem no_small_integer {x y z : ℤ} (hz : 0≤z) (hz' : z<100) : x^3+y^3+z^3≠114 := by
  intro eqn
  let zn : Fin 100 := ⟨z.toNat,by omega⟩
  let K := ((114:ℤ)-z^3).natAbs
  let d := (x+y).natAbs
  let t := (x-y).natAbs
  have ze : (zn:ℤ)=z := Int.toNat_of_nonneg hz
  have bounds : 0<K ∧ K<1000000 := by simpa only [ze] using smallBound zn
  have e : (x+y)*((x+y)^2+3*(x-y)^2)=4*(114-z^3) := by linear_combination 4*eqn
  have hnat : d^3+3*d*t^2=4*K := by
    have eq := congrArg Int.natAbs e
    rw [Int.natAbs_mul,Int.natAbs_mul] at eq
    change d*((x+y)^2+3*(x-y)^2).natAbs=4*K at eq
    have hw : ((x+y)^2+3*(x-y)^2).natAbs=d^2+3*t^2 := by
      apply Nat.cast_injective (R:=ℤ)
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,d,t,Int.natCast_natAbs,
        abs_of_nonneg (by positivity : (0:ℤ)≤(x+y)^2+3*(x-y)^2),sq_abs]
    rw [hw] at eq; nlinarith [eq]
  have hd : d<160 := by
    by_contra! bad
    have big := Nat.pow_le_pow_left bad 3
    omega
  have dn : d≠0 := by intro w; simp [w,bounds.1.ne'] at hnat
  have extract : (4*K-d^3)/(3*d)=t^2 := by
    rw [←hnat,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero dn))]
  have upper : d^3≤4*K := by omega
  have rem : (4*K-d^3)%(3*d)=0 := by rw [←hnat,Nat.add_sub_cancel_left]; simp
  have ok : candidate K d=true := by
    unfold candidate
    rw [if_neg (by simp [dn,not_lt.mpr upper,rem]),extract]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not]
    rintro ⟨h₁,h₂⟩
    have small : near (t^2)<t := lt_of_not_ge (fun bad => (not_lt.mpr (Nat.pow_le_pow_left bad 2)) h₁)
    exact (not_lt.mpr (Nat.pow_le_pow_left (show near (t^2)+1≤t by omega) 2)) h₂
  have fail := smallCheck zn ⟨d,hd⟩
  rw [ze] at fail; exact Bool.noConfusion (ok.symm.trans fail)

/-- The secant coordinate for the checked center cannot occur in an
integer solution, for any rational point of the binary plane section. -/
public theorem no_mixed_chord {u v : ℚ} (h : u^3+v^3=114) {x y z : ℤ}
    (coordinate : (z:ℚ)=numerator u v/denominator u v) : x^3+y^3+z^3≠114 := by
  have range := chord_range h
  rw [←coordinate] at range
  apply no_small_integer
  · exact_mod_cast range.1.le
  · exact_mod_cast range.2

end ThreeCubesResearch.TwoCubeChord114
