import Dec28CompressSize

/-! Despite the simultaneous local construction, this integral family misses three times a prime power. -/
namespace ThreeCubesResearch.Compress

variable {a b j c p : ℤ}

theorem cofactor_away (hp : Prime p) (hd : p∣L a b j) (h : ¬p∣324) :
    ¬p∣cofactor a b j := by
  intro u
  have t : p∣a^3*L a b j^2*(L a b j+1)^3 :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2≠0)) _) _
  have x : p∣108*b^3 := by
    unfold cofactor at u
    simpa using dvd_add u t
  have e := hp.dvd_of_dvd_pow ((hp.dvd_or_dvd x).resolve_left
    (fun y => h (dvd_trans y (by decide))))
  have z := L_one (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right e a) j)
  exact hp.not_isUnit (isUnit_of_dvd_one (by simpa using dvd_sub hd z))

theorem not_prime_power (he : 6*c=A a b j) (nt : v a b j≠0)
    (h : 3∣value a b j c) (hh : ¬9∣value a b j c)
    (hp : Prime p) (k : ℕ) : ¬ value a b j c ∣ 3*p^k := by
  intro dv
  have dt := hard h hh
  have h3 := abs_three nt dt
  have eq : L a b j * cofactor a b j ∣ 324*p^k := by
    rw [←product he,show (324:ℤ)*p^k=108*(3*p^k) by ring]
    exact mul_dvd_mul_left _ dv
  have dv' := dvd_trans (factor_dvd a b j) (dvd_trans (dvd_mul_right _ _) eq)
  have cp := factor_cp dt
  have dp : p∣factor (v a b j) := by
    by_contra hs
    have g := (hp.coprime_iff_not_dvd.mpr hs).symm
    exact factor_nonunit h3 (g.pow_right.isUnit_of_dvd (cp.dvd_of_dvd_mul_left dv'))
  have nd : ¬p∣324 := fun y => hp.not_isUnit (cp.isUnit_of_dvd' dp y)
  have g := cofactor_away hp (dvd_trans dp (factor_dvd a b j)) nd
  have t := (hp.coprime_iff_not_dvd.mpr g).symm
  have s : cofactor a b j ∣ 324 :=
    t.pow_right.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_left _ _) eq)
  exact (not_le.mpr (size h3)) (Int.le_of_dvd (by decide : (0:ℤ)<324) ((abs_dvd ..).mpr s))

#print axioms not_prime_power

end ThreeCubesResearch.Compress
