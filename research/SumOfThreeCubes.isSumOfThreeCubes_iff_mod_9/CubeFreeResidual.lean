import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integral three-cube representations induce a cube-free binomial Thue
equation. A finite square test excludes a prescribed third coordinate at
every possible size of the other two coordinates. -/

namespace ThreeCubesResearch.CubeFreeResidual

def CubeFree (m : ℕ) : Prop := ∀ p : ℕ, p.Prime → ¬p^3∣m

theorem factor (N : ℕ) (hp : 0<N) :
    ∃ m u : ℕ, 0<m ∧ 0<u ∧ CubeFree m ∧ N=m*u^3 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases free : CubeFree N
    · exact ⟨N,1,hp,by decide,free,by simp⟩
    unfold CubeFree at free
    push Not at free
    obtain ⟨p,prime,k,hk⟩ := free
    have hkpos : 0<k := by
      by_contra! h
      have hz : k=0 := by omega
      rw [hz,mul_zero] at hk
      omega
    have hklt : k<N := by
      rw [hk]
      have h : 1<p^3 := one_lt_pow₀ prime.one_lt (by decide)
      simpa using Nat.mul_lt_mul_of_pos_right h hkpos
    obtain ⟨m,u,hm,hu,hf,he⟩ := ih k hklt hkpos
    exact ⟨m,p*u,hm,Nat.mul_pos prime.pos hu,hf,by rw [hk,he]; ring⟩

theorem residual {n z : ℤ} (hn : n≠z^3) :
    ∃ m : ℕ, ∃ u : ℤ, 0<m ∧ u≠0 ∧ CubeFree m ∧ z^3+(m:ℤ)*u^3=n := by
  let r := n-z^3
  have hr : r≠0 := sub_ne_zero.mpr hn
  obtain ⟨m,v,hm,hv,hf,e⟩ := factor r.natAbs (Int.natAbs_pos.mpr hr)
  have lift : (r.natAbs:ℤ)=(m:ℤ)*(v:ℤ)^3 := by exact_mod_cast e
  have eqn : |r|=(m:ℤ)*(v:ℤ)^3 := by simpa using lift
  rcases le_or_gt 0 r with hp|hp
  · rw [abs_of_nonneg hp] at eqn
    exact ⟨m,v,hm,by exact_mod_cast hv.ne',hf,by dsimp [r] at eqn; linear_combination -eqn⟩
  · rw [abs_of_neg hp] at eqn
    exact ⟨m,-(v:ℤ),hm,neg_ne_zero.mpr (by exact_mod_cast hv.ne'),hf,by
      dsimp [r] at eqn; linear_combination eqn⟩

def test (D B : ℕ) := (List.range (B+1)).any fun s =>
  let v := Nat.sqrt ((4*D-s^3)/(3*s))
  decide (0<s ∧ s^3+3*s*v^2=4*D)

private theorem factor_bound (x y : ℤ) :
    (x+y).natAbs^3+3*(x+y).natAbs*(x-y).natAbs^2=4*(x^3+y^3).natAbs := by
  have e := congrArg abs (show (x+y)*((x+y)^2+3*(x-y)^2)=4*(x^3+y^3) by ring)
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0≤(x+y)^2+3*(x-y)^2 by positivity),
    abs_of_nonneg (by decide : (0:ℤ)≤4)] at e
  zify
  rw [sq_abs (x-y)]
  calc
    abs (x+y)^3+3*abs (x+y)*(x-y)^2 = abs (x+y)*((x+y)^2+3*(x-y)^2) := by
      rw [← sq_abs (x+y)]; ring
    _ = _ := e

theorem test_of_sum {k x y : ℤ} {B : ℕ} (hk : k≠0) (h : x^3+y^3=k)
    (bound : 4*k.natAbs<(B+1)^3) : test k.natAbs B=true := by
  let s := (x+y).natAbs
  let v := (x-y).natAbs
  have e : s^3+3*s*v^2=4*k.natAbs := by simpa [s,v,h] using factor_bound x y
  have hs : 0<s := by
    by_contra! h
    have hz : s=0 := by omega
    have := Int.natAbs_pos.mpr hk
    simp [hz] at e
    omega
  have hB : s<B+1 := by
    by_contra! ge
    have := Nat.pow_le_pow_left ge 3
    omega
  have he : (4*k.natAbs-s^3)/(3*s)=v^2 := by
    rw [←e,Nat.add_sub_cancel_left]
    exact Nat.mul_div_cancel_left _ (by positivity)
  apply List.any_eq_true.mpr
  refine ⟨s,List.mem_range.mpr hB,?_⟩
  dsimp only
  rw [he,Nat.sqrt_eq']
  exact decide_eq_true ⟨hs,e⟩

theorem exclude {n z : ℤ} {B : ℕ} (hk : n-z^3≠0)
    (bound : 4*(n-z^3).natAbs<(B+1)^3) (reject : test (n-z^3).natAbs B=false) :
    ∀ x y : ℤ, x^3+y^3+z^3≠n := by
  intro x y he
  have bad := test_of_sum hk (show x^3+y^3=n-z^3 by linear_combination he) bound
  simp [reject] at bad


def rejects (n z : ℤ) : Bool :=
  let d := (n-z^3).natAbs
  let b := 2*z.natAbs+10
  decide (n-z^3≠0 ∧ 4*d<(b+1)^3) && !(test d b)

theorem excludes_list {n : ℤ} {L : List ℤ} (ok : L.all (rejects n)=true)
    {z : ℤ} (hz : z∈L) (x y : ℤ) : x^3+y^3+z^3≠n := by
  have eqn := List.all_eq_true.mp ok z hz
  simp only [rejects,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at eqn
  exact exclude eqn.1.1 eqn.1.2 eqn.2 x y

end ThreeCubesResearch.CubeFreeResidual
