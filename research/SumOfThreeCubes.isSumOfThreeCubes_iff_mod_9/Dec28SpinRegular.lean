import Dec28SpinClean
import Dec26LocalPatch
import Mathlib.Data.ZMod.Units

/-! Local charts for the two easy cube cases and the noncube case. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

variable {p : ℕ} {n x y z : ℤ}

theorem unit_of_ne [Fact p.Prime] {a : ℤ} (k : ℕ) (h : (a : ZMod p) ≠ 0) :
    IsCoprime ((p:ℤ)^k) a :=
  ((ZMod.coe_int_isUnit_iff_isCoprime a p).mp (isUnit_iff_ne_zero.mpr h)).pow_left

theorem regular (hp : p.Prime) (k : ℕ)
    (e : source x y z ≡ n [ZMOD (p:ℤ)^k])
    (a : (x:ZMod p)+z≠0) (b : (x:ZMod p)^2-x*y+y^2≠0)
    (c : (x:ZMod p)-y+z≠0) : Clean n ((p:ℤ)^k) x y z := by
  let : Fact p.Prime := ⟨hp⟩
  apply clean_of_unit e
  · apply unit_of_ne
    unfold denominator energy
    push_cast
    exact mul_ne_zero (pow_ne_zero 2 a) b
  · apply unit_of_ne
    push_cast
    exact c

theorem cube_unit (hp : p.Prime) (np : p≠3) (k : ℕ)
    {a : ZMod p} (ha : a≠0) (he : a^3=(n:ZMod p)) :
    ∃ x y z : ℤ, Clean n ((p:ℤ)^k) x y z := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx,hd⟩ := CubicPatch.cube_smooth hp np ha he k
  refine ⟨x,0,0,regular hp k ?_ ?_ ?_ ?_⟩
  · exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by simpa [source] using hd))
  all_goals simp [hx,ha]

theorem clean_zero (hp : p.Prime) (np : p≠3) (nt : p≠2) (k : ℕ)
    (hn : (n:ZMod p)=0) :
    ∃ x y z : ℤ, Clean n ((p:ℤ)^k) x y z := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2:ZMod p)≠0 := by
    rw [Ne,← Nat.cast_ofNat (n:=2),ZMod.natCast_eq_zero_iff,
      Nat.prime_dvd_prime_iff_eq hp Nat.prime_two]
    exact nt
  obtain ⟨z,hz,hd⟩ := CubicPatch.cube_smooth (n:=n-1) hp np
    (show (-1:ZMod p)≠0 by simp) (by simp [hn]; ring) k
  refine ⟨0,1,z,regular hp k ?_ ?_ ?_ ?_⟩
  · apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    convert hd using 1
    unfold source
    ring
  · simp [hz]
  · simp
  · convert neg_ne_zero.mpr h2 using 1
    rw [hz]
    push_cast
    ring

theorem regular_of_noncube (hp : p.Prime) {k : ℕ} (hk : 0<k)
    (he : source x y z ≡ n [ZMOD (p:ℤ)^k])
    (hn : ¬∃ a : ZMod p, a^3=n) (hc : (x:ZMod p)-y+z ≠ 0) :
    Clean n ((p:ℤ)^k) x y z := by
  have e := (ZMod.intCast_eq_intCast_iff ..).mpr (he.of_dvd (dvd_pow_self _ hk.ne'))
  unfold source at e
  push_cast at e
  apply regular hp k he _ _ hc
  · intro h
    apply hn
    refine ⟨y,?_⟩
    linear_combination e - ((x:ZMod p)^2-x*z+z^2)*h
  · intro h
    apply hn
    refine ⟨z,?_⟩
    linear_combination e - ((x:ZMod p)+y)*h

end ThreeCubesResearch.Spin
