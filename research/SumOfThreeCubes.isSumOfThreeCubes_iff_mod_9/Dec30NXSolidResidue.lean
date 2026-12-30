import Dec30NXSolidSimple

/-! Finite residue input with the valuation bounds at every prime other than three. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne

set_option maxHeartbeats 2000000

namespace Solid

variable {p n x : ℤ} {k : ℕ}

theorem residue_x (h : Prime p) (j : ¬p∣n) (e : p∣n-(line x).norm)
    (v : ¬p∣3*(2*x-1)) (w : k≠0) :
    ∃ a b : ℤ, ¬p^3∣b ∧ ¬p^2∣(line a).norm ∧ b^3 ≡ n-(line a).norm [ZMOD p^k] := by
  have i : p∣3*x^2+(-3)*x+(1+p^3-n) := by
    rw [line_formula] at e
    obtain ⟨t,l⟩ := e
    exact ⟨p^2-t,by linear_combination -l⟩
  have t : IsCoprime (2*3*x+ -3) p := by
    rw [show 2*3*x+ -3=3*(2*x-1) by ring]
    exact (h.coprime_iff_not_dvd.mpr v).symm
  obtain ⟨a,_,y,q⟩ := quad i t k
  have f : p^3 ≡ n-(line a).norm [ZMOD p^k] := by
    rw [line_formula]
    exact Int.modEq_iff_dvd.mpr ⟨-y,by linear_combination -q⟩
  refine ⟨a,p,?_,?_,f⟩
  · exact fun u => not_unit_pow h 1 (by simpa using (pow_dvd_pow _ (by decide : 2≤3)).trans u)
  apply pow_not _ (by decide)
  intro a
  have g := (f.of_dvd (dvd_pow_self _ w)).dvd_iff.mp (dvd_pow_self _ (by decide))
  exact j (by simpa using dvd_add g a)

theorem residue_two :
    ∀ t : ZMod 2, t≠0 → 0^3+(1-0)^3+0^3=t ∧
      ((3:ZMod 2)*0^2≠0 ∨ 3*(2*0-1)≠(0:ZMod 2)) := by decide

section
variable {p : ℕ} [hp : Fact p.Prime]

theorem residue_finite (s : ¬(p:ℤ)∣3) (i : ¬(p:ℤ)∣n) :
    ∃ x z : ZMod p, x^3+(1-x)^3+z^3=n ∧
      (3*z^2≠0 ∨ 3*(2*x-1)≠0) := by
  by_cases q : p=2
  · subst p
    exact ⟨0,0,by
      have v := mt (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mp i
      exact residue_two _ v⟩
  have w : 5≤p := by
    have t := hp.out.two_le
    have k : p≠3 := by rintro rfl; exact s (by simp)
    have l : p≠4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp.out
    omega
  simpa using PairSumFibers.good_reduction w (n:ZMod p) 1 one_ne_zero

theorem unit_seed (s : ¬(p:ℤ)∣3) (i : ¬(p:ℤ)∣n) (w : k≠0) : Seed n ((p:ℤ)^k) := by
  have r := Nat.prime_iff_prime_int.mp hp.out
  obtain ⟨x,z,u,v⟩ := residue_finite s i
  have f : (z.val:ℤ)^3 ≡ n-(line x.val).norm [ZMOD p] := by
    rw [←ZMod.intCast_eq_intCast_iff,line_formula]
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    linear_combination u
  have o : ∃ a b : ℤ, ¬(p:ℤ)^3∣b ∧ ¬(p:ℤ)^2∣(line a).norm ∧
      b^3 ≡ n-(line a).norm [ZMOD (p:ℤ)^k] := by
    by_cases a : (p:ℤ)∣(z.val:ℤ)
    · have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr a
      rw [Int.cast_natCast,ZMod.natCast_zmod_val] at e
      have g := v.resolve_left (by simp [e])
      apply residue_x r i (f.dvd_iff.mp (dvd_pow a (by decide))) _ w
      intro j
      exact g (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr j)
    exact residue_y r s f a w
  obtain ⟨a,b,t,j,e⟩ := o
  exact from_image r _ t j e (image_unit i s w e)

theorem away_seed (s : ¬(p:ℤ)∣3) (n : ℤ) (w : k≠0) : Seed n ((p:ℤ)^k) := by
  by_cases i : (p:ℤ)∣n
  · have r := Nat.prime_iff_prime_int.mp hp.out
    have v : ¬(p:ℤ)∣n-1 := fun e => r.not_isUnit (isUnit_of_dvd_one (by simpa using dvd_sub i e))
    exact seed_one r (Toric.away_cube (s:=-1) (by simpa using i)
      ⟨-1,0,by ring⟩ (r.coprime_iff_not_dvd.mpr s).symm) v w
  exact unit_seed s i w
end

#print axioms residue_x
#print axioms away_seed

end Solid

end ThreeCubesResearch.NX
