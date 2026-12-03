import PairSumFibers

/-! A unit pair sum on every admissible target, and its quadratic fibers. -/
namespace ThreeCubesResearch.QuadraticIntegralPairFibers

open ThreeCubesResearch.PairSumFibers

def pairSum (n : ℤ) : ℤ := if n%9=1 ∨ n%9=3 ∨ n%9=7 then -1 else 1

def first (n : ℤ) : ℤ := if n%9=1 ∨ n%9=3 then 1 else if n%9=6 ∨ n%9=8 then -1 else 0

theorem unit_sum (n : ℤ) : pairSum n=1 ∨ pairSum n= -1 := by
  simp only [pairSum]
  split <;> simp

private theorem three_table : ∀ i : Fin 27, i.val%9≠4 → i.val%9≠5 →
    ∃ c : Fin 9, c.val%3≠0 ∧
      (first i.val:ZMod 27)^3+((pairSum i.val:ZMod 27)-(first i.val:ZMod 27))^3+
      (c.val:ZMod 27)^3=i.val := by decide +kernel

theorem at_three (n : ℤ) (h₄ : n%9≠4) (h₅ : n%9≠5) :
    ∃ Z : ℤ_[3], (first n:ℤ_[3])^3+((pairSum n:ℤ_[3])-(first n:ℤ_[3]))^3+Z^3=n := by
  let i : Fin 27 := ⟨(n%27).toNat,by omega⟩
  have hi : (i.val:ℤ)=n%27 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hn : (i.val:ℤ)%9=n%9 := by omega
  have hs : pairSum i.val=pairSum n := by simp only [pairSum,hn]
  have hx : first i.val=first n := by simp only [first,hn]
  have hi₄ : i.val%9≠4 := by omega
  have hi₅ : i.val%9≠5 := by omega
  obtain ⟨c,hc,eq⟩ := three_table i hi₄ hi₅
  have ir : (i.val:ZMod 27)=(n:ZMod 27) := by
    rw [← Int.cast_natCast (R:=ZMod 27),hi]; exact ZMod.intCast_mod n 27
  rw [hs,hx,ir] at eq
  let N := n-(first n)^3-(pairSum n-first n)^3
  obtain ⟨Z,hZ⟩ := three_lift N c.val (by omega) (by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 27).mp
    dsimp [N]; push_cast; linear_combination eq)
  dsimp [N] at hZ
  push_cast at hZ
  exact ⟨Z,by linear_combination hZ⟩

private theorem two_table : ∀ N d : ZMod 2, d=1 → ∃ x z : ZMod 2,
    x^3+(d-x)^3+z^3=N ∧ (3*z^2≠0 ∨ 3*d*(2*x-d)≠0) := by decide

private theorem two_unit (s : ℤ) (h : s=1 ∨ s= -1) : (s:ZMod 2)=1 := by
  rcases h with rfl|rfl <;> decide

theorem everywhere (n : ℤ) (h₄ : n%9≠4) (h₅ : n%9≠5) (p : ℕ) [hp : Fact p.Prime] :
    ∃ X Z : ℤ_[p], X^3+((pairSum n:ℤ_[p])-X)^3+Z^3=n := by
  have pp := hp.out
  by_cases h₃ : p=3
  · subst p
    obtain ⟨Z,hZ⟩ := at_three n h₄ h₅
    exact ⟨first n,Z,hZ⟩
  by_cases h₂ : p=2
  · subst p
    obtain ⟨x,z,h,der⟩ := two_table n (pairSum n) (two_unit _ (unit_sum n))
    exact lift_fiber n (pairSum n) x z h der
  have hg : 5≤p := by by_contra! hh; interval_cases p <;> norm_num at *
  have hd : (pairSum n:ZMod p)≠0 := by rcases unit_sum n with hh|hh <;> simp [hh]
  obtain ⟨x,z,h,der⟩ := good_reduction hg n (pairSum n) hd
  exact lift_fiber n (pairSum n) x z h der

variable {R : Type*} [CommRing R]

theorem cubic_discriminant (s x z : R) :
    4*(x^3+(s-x)^3+z^3)-4*z^3-s^3=3*s*(2*x-s)^2 := by ring

theorem monic_pair {s x z m n : R} (root : x^2-s*x+m=0)
    (level : 3*s*m=s^3+z^3-n) : x^3+(s-x)^3+z^3=n := by
  linear_combination 3*s*root - level

theorem disjoint_values {s t d e n z : R} (hs : 3*s*d=4*(n-z^3)-s^3)
    (ht : 3*t*e=4*(n-z^3)-t^3) : 3*(s*d-t*e)=t^3-s^3 := by
  linear_combination hs-ht

theorem auxiliary_modulus (n h : ℤ) : (-n*h)^3-n= -n*(1+n^2*h^3) := by ring

theorem missing_unit_at_seven : ∀ x z : ZMod 7,
    x^3+(1-x)^3+z^3=3 → 2*x-1=0 := by decide

theorem soluble_other_sum : (2:ℤ)^3+2^3+2^3=24 := by decide

theorem mordell_at_twenty_four {x z : ℚ} (lev : x^3+(1-x)^3+z^3=24) :
    (9*x-5)^2+(9*x-5)=(-3*z)^3+641 := by linear_combination 27*lev

end ThreeCubesResearch.QuadraticIntegralPairFibers
