import Dec26GURecSigned

/-! Local unit pair sums depend on only one ternary digit. -/
namespace ThreeCubesResearch.GURec
open PairSumFibers QuadraticIntegralPairFibers

variable {n s a N : ℤ}

private theorem unit_cube (h : N%9=1 ∨ N%9=8) :
    ∃ Z : ℤ_[3], Z^3=N := by
  rcases h with h|h
  · obtain ⟨k,hk⟩ : (9:ℤ)∣N-1 := by omega
    exact three_lift N (1+3*k) (by omega) ⟨k^2*(1+k),by linear_combination -hk⟩
  · obtain ⟨k,hk⟩ : (9:ℤ)∣N+1 := by omega
    exact three_lift N (-1+3*k) (by omega) ⟨k^2*(-1+k),by linear_combination -hk⟩

private theorem two_residues (h₄ : n%9≠4) (h₅ : n%9≠5) :
    (n-first n^3-(pairSum n-first n)^3)%9=1 ∨
      (n-first n^3-(pairSum n-first n)^3)%9=8 := by
  unfold first pairSum
  split_ifs <;> norm_num <;> omega

theorem unit_three (h₄ : n%9≠4) (h₅ : n%9≠5) (hs : s ≡ pairSum n [ZMOD 3]) :
    ∃ Y X : ℤ_[3], Y^3+((s:ℤ_[3])-Y)^3+X^3=n := by
  have hx := two_residues h₄ h₅
  obtain ⟨k,hk⟩ := hs.symm.dvd
  have eq : n-first n^3-(s-first n)^3 ≡ n-first n^3-(pairSum n-first n)^3 [ZMOD 9] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨k*((pairSum n-first n)^2+3*k*(pairSum n-first n)+3*k^2),?_⟩
    rw [show s=pairSum n+3*k by omega]
    ring
  unfold Int.ModEq at eq
  obtain ⟨X,hX⟩ := unit_cube (N:=n-first n^3-(s-first n)^3) (by rw [eq];exact hx)
  push_cast at hX
  exact ⟨first n,X,by linear_combination hX⟩

private theorem smooth_two : ∀ N d : ZMod 2, d≠0 → ∃ y x : ZMod 2,
    y^3+(d-y)^3+x^3=N ∧ (3*x^2≠0 ∨ 3*d*(2*y-d)≠0) := by decide

theorem local_unit (h₄ : n%9≠4) (h₅ : n%9≠5) (hs : s ≡ pairSum n [ZMOD 3])
    (p : ℕ) [hp : Fact p.Prime] (h : (s:ZMod p)≠0) :
    ∃ Y X : ℤ_[p], Y^3+((s:ℤ_[p])-Y)^3+X^3=n := by
  have hq := hp.out
  by_cases h₃ : p=3
  · subst p
    exact unit_three h₄ h₅ hs
  by_cases h₂ : p=2
  · subst p
    obtain ⟨y,x,e,q⟩ := smooth_two n s h
    exact lift_fiber n s y x e q
  have hg : 5≤p := by by_contra! hh; interval_cases p <;> norm_num at *
  obtain ⟨y,x,e,q⟩ := good_reduction hg n s h
  exact lift_fiber n s y x e q

#print axioms local_unit
end ThreeCubesResearch.GURec
