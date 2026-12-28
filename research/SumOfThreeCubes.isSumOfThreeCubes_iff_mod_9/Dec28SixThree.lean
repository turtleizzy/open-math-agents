import Dec28SixAxis

/-! The ramified prime fixes the two forbidden classes and the extra square obstruction. -/
namespace ThreeCubesResearch.Sixth

open CubicReturn.Line

variable {n j : ℤ}

theorem at_three (h : Good n) (k : ℕ) : At n j 3 k := by
  have hb : ¬ (↑(3:ℕ):ℤ)∣B n j := no_B Nat.prime_three (dvd_mul_of_dvd_left (by decide) _)
  obtain ⟨a,t,hu,x⟩ := BinaryRoot.pair_three h.1
  have e := (x.resolve_left (fun y => h.2.2.1 y.1)).2
  have ax : form n j a t ≡ t^3-2*a^3 [ZMOD 9] := form_axis (dvd_mul_of_dvd_left (by decide) _)
  have div : 9 ∣ K n j*a^3-(n-t^3) := by
    convert (e.trans ax.symm).dvd using 1
    unfold form
    ring
  have hk : ¬3∣K n j := by
    have q := (axis (j:=j) (show (3:ℤ)∣252*n from dvd_mul_of_dvd_left (by decide) _)).2.2.dvd
    omega
  have uh : ¬3∣K n j*a^2 := fun d =>
    hu (Int.prime_three.dvd_of_dvd_pow ((Int.prime_three.dvd_or_dvd d).resolve_left hk))
  obtain ⟨c,hc⟩ := cube_three (K n j) (n-t^3) a uh div (k+1)
  apply use_form (c:=c) (m:=t) Nat.prime_three hb k
  · norm_num
    symm
    apply Int.modEq_iff_dvd.mpr
    rw [show form n j c t - n=K n j*c^3-(n-t^3) by unfold form;ring]
    exact dvd_trans (pow_dvd_pow _ (show k≤k+1 by omega)) hc
  intro _ d
  have v3 : 3∣K n j*c^3 := dvd_mul_of_dvd_right (dvd_pow (by simpa using d) (by decide)) _
  have v := dvd_sub v3 (dvd_trans (dvd_pow_self _ (by omega)) hc)
  have r : 3 ∣ n-t^3 := by simpa using v
  have y := dvd_add (dvd_trans (by decide : (3:ℤ)∣9) div) r
  apply hu
  apply Int.prime_three.dvd_of_dvd_pow (n:=3)
  exact (Int.prime_three.dvd_or_dvd (by simpa using y : 3∣K n j*a^3)).resolve_left hk

#print axioms at_three

end ThreeCubesResearch.Sixth
