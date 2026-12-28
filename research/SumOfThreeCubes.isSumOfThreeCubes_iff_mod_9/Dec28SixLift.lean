import Dec28SixRow

/-! Every introduced prime admits a unit cube lift to every power. -/
namespace ThreeCubesResearch.Sixth

open CubicReturn.Line

variable {n j : ℤ} {p : ℕ}

theorem prime_unit (hp : p.Prime) (hw : (p:ℤ)∣W n j) :
    ¬ (p:ℤ)∣3 ∧ ¬ (p:ℤ)∣n := by
  constructor
  · exact fun d => away hp hw (dvd_trans d ⟨38*n*(798*j),by ring⟩)
  · exact fun d => away hp hw (dvd_trans d ⟨114*(798*j),by ring⟩)

theorem lift (hp : p.Prime) (hw : (p:ℤ)∣W n j) (k : ℕ) :
    ∃ z : ℤ, z^3 ≡ n [ZMOD (p:ℤ)^k] := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := prime_cube hp hw
  obtain ⟨h3,hn⟩ := prime_unit hp hw
  have h3' : (3:ZMod p) ≠ 0 := by exact_mod_cast CRSplit.cast_ne h3
  have nr : r ≠ 0 := fun er => CRSplit.cast_ne hn (by rw [←hr,er];simp)
  obtain ⟨z,hz⟩ := cube_regular p 1 n r.val (by
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact mul_ne_zero h3' (pow_ne_zero 2 nr)) (by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      push_cast
      rw [ZMod.natCast_zmod_val,hr]
      ring) k
  exact ⟨z,Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by simpa using hz))⟩

theorem crt_lift (M : ℕ) (hm : M ≠ 0)
    (supp : ∀ p : ℕ, p.Prime → p∣M → (p:ℤ)∣W n j) :
    ∃ z : ℤ, z^3 ≡ n [ZMOD M] := by
  induction M using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact ⟨0,by simp [Int.modEq_iff_dvd]⟩
  | prime_pow p k hp hk =>
    rw [Nat.cast_pow]
    exact lift hp (supp p hp (dvd_pow_self _ (by omega))) k
  | coprime x y hx hy cp ihx ihy =>
    obtain ⟨a,ha⟩ := ihx (by omega) (fun p h d => supp p h (dvd_mul_of_dvd_left d _))
    obtain ⟨b,hb⟩ := ihy (by omega) (fun p h d => supp p h (dvd_mul_of_dvd_right d _))
    obtain ⟨z,e,f⟩ := NormLift.crt cp.isCoprime a b
    rw [Nat.cast_mul]
    exact ⟨z,NormLift.combine cp.isCoprime ((e.symm.pow 3).trans ha) ((f.symm.pow 3).trans hb)⟩

#print axioms crt_lift

end ThreeCubesResearch.Sixth
