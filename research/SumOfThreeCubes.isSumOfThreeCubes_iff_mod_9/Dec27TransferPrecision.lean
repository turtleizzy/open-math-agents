import Dec27TransferCRT
import Dec27CRLift
import Dec27CRSplitLift

/-! Two cubic lifts give a scalar ninth power at every prescribed prime power. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

open CubicReturn.Line
variable {p P M : ℕ} {W F b : ℤ}

theorem ninth_three (h : W ≡ F [ZMOD 27]) (hu : ¬3∣F) (k : ℕ) :
    ∃ t : ℤ, t^9*W ≡ F [ZMOD (3:ℤ)^k] := by
  let G (x : ℤ) := W*(1+9*x)^3-F
  have g0 : 27 ∣ G 0 := by simpa [G] using Int.modEq_iff_dvd.mp h.symm
  have hw : (W:ZMod 3)≠0 :=
    mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (mt (h.of_dvd (by decide : (3:ℤ)∣27)).dvd_iff.mp hu)
  have step (x y : ℤ) : ∃ q : ℤ, G (x+y)=G x+27*y*(W+(3:ℕ)*q) :=
    ⟨W*(3*(2*x+y)+9*(3*x^2+3*x*y+y^2)),by unfold G;push_cast;ring⟩
  obtain ⟨x,hx⟩ := affine_lift 3 27 W G hw g0 step k
  obtain ⟨t,ht⟩ := cube_three 1 (1+9*x) 1 (by decide) (by simp) k
  have a : t^3 ≡ 1+9*x [ZMOD (3:ℤ)^k] :=
    (Int.modEq_iff_dvd.mpr (by simpa using ht)).symm
  have c : W*(1+9*x)^3 ≡ F [ZMOD (3:ℤ)^k] :=
    (Int.modEq_iff_dvd.mpr (dvd_trans (dvd_mul_left _ 27) (by simpa [G] using hx :
      27*(3:ℤ)^k ∣ W*(1+9*x)^3-F))).symm
  exact ⟨t,by rw [mul_comm,show t^9=(t^3)^3 by ring];exact ((a.pow 3).mul_left W).trans c⟩

theorem ninth_regular (hp : p.Prime) (ne : p≠3)
    (h : W ≡ F [ZMOD p]) (hu : ¬(p:ℤ)∣F) (k : ℕ) :
    ∃ t : ℤ, t^9*W ≡ F [ZMOD (p:ℤ)^k] := by
  have : Fact p.Prime := ⟨hp⟩
  have pr := Nat.prime_iff_prime_int.mp hp
  have h3 : ¬(p:ℤ)∣3 := by exact_mod_cast mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ne
  have hw := pr.coprime_iff_not_dvd.mpr (mt h.dvd_iff.mp hu)
  obtain ⟨u,e,hu'⟩ := CRSplit.lift_root (a:=1) (p:=p) (fun x => W*x^3-F)
    (fun x => 3*W*x^2) (fun x y => ⟨W*(3*x+y),by ring⟩)
    (by simpa using Int.modEq_iff_dvd.mp h.symm) (by
      intro x hx
      have cx := pr.coprime_iff_not_dvd.mpr (mt hx.dvd_iff.mp pr.not_dvd_one)
      exact ((pr.coprime_iff_not_dvd.mpr h3).mul_right hw).mul_right cx.pow_right) k
  have c : W*u^3 ≡ F [ZMOD (p:ℤ)^k] :=
    (Int.modEq_iff_dvd.mpr (dvd_trans (pow_dvd_pow _ (Nat.le_succ k)) hu')).symm
  obtain ⟨t,ht⟩ := cube_regular p 1 u 1
    (by simpa using mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h3)
    (by simpa using Int.modEq_iff_dvd.mp e) k
  have a : t^3 ≡ u [ZMOD (p:ℤ)^k] := (Int.modEq_iff_dvd.mpr (by simpa using ht)).symm
  exact ⟨t,by rw [mul_comm,show t^9=(t^3)^3 by ring];exact ((a.pow 3).mul_left W).trans c⟩

theorem ninth (r : Range b P M) (hu : Free P F)
    (h : ∀ p : ℕ, p.Prime → p≤P → W ≡ F [ZMOD digits p]) :
    ∃ t : ℤ, t^9*W ≡ F [ZMOD M] := by
  have solve (p : ℕ) (hp : p.Prime) (hl : p≤P) :
      ∃ t : ℤ, t^9*W ≡ F [ZMOD (p:ℤ)^M] := by
    by_cases he : p=3
    · subst p
      simpa using ninth_three (h 3 hp hl) (hu 3 hp hl) M
    · exact ninth_regular hp he (by simpa [digits,he] using h p hp hl) (hu p hp hl) M
  choose! a ha using solve
  obtain ⟨t,ht⟩ := mix_int P a (fun _ => M)
  exact ⟨t,full_precision r (fun p hp hl => (((ht p hp hl).pow 9).mul_right W).trans (ha p hp hl))⟩

#print axioms ninth

end ThreeCubesResearch.ResidualTransfer
