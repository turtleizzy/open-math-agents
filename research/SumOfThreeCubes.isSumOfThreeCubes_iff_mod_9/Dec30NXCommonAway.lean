import Dec30NXCommonCritical

/-! Replacing the critical pair coordinate at primes other than three. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {p : ℕ} [hp : Fact p.Prime] {x n z : ℤ} {k : ℕ}

theorem replace_zero (q : ¬(p:ℤ)∣3) (h : (p:ℤ)^4∣1-2*x)
    (e : (p:ℤ)∣n-(line x).norm) (b : k≠0) : Ready n p k := by
  have w := Nat.prime_iff_prime_int.mp hp.out
  obtain ⟨u,l,_⟩ := critical w h
  have v : ¬(p:ℤ)∣n := fun r => w.coprime_iff_not_dvd.mp l.symm
    (by simpa using dvd_sub r e)
  have t := (dvd_pow_self _ (by decide : 4≠0)).trans h
  obtain ⟨y,i,j⟩ := thin_line w q (x+3)
  have r : (-3:ℤ)^3 ≡ n-(line (x+3)).norm [ZMOD p] := by
    rw [line_formula] at e ⊢
    obtain ⟨a,d⟩ := e
    obtain ⟨c,f⟩ := t
    exact Int.modEq_iff_dvd.mpr ⟨a+9*c,by linear_combination d+9*f⟩
  have g := r.trans ((line_cong i).norm.sub_left n)
  obtain ⟨s,a,o⟩ := Sync.lift g ((w.coprime_iff_not_dvd.mpr q).symm.mul_left
    ((w.coprime_iff_not_dvd.mpr (show ¬(p:ℤ)∣-3 by simpa using q)).symm.pow_left)) k
  refine ⟨y,s,pow_not (fun l => q (by simpa using a.dvd_iff.mpr l)) (by decide),j,
    pow_not ?_ (by decide),o,image_unit v q b o⟩
  intro m
  have d := ((i.mul_left 2).sub_left 1).dvd_iff.mpr m
  have w₆ : (p:ℤ)∣2*3 := by
    rw [show (2:ℤ)*3=1-2*x-(1-2*(x+3)) by ring]
    exact dvd_sub t d
  exact q ((w.dvd_or_dvd w₆).resolve_left u)

theorem ready_away (q : ¬(p:ℤ)∣3) (h : (p:ℤ)^4∣1-2*x)
    (e : z^3 ≡ n-(line x).norm [ZMOD p]) (b : k≠0)
    (v : Image ((p:ℤ)^k) n (line x)) : Ready n p k := by
  have w := Nat.prime_iff_prime_int.mp hp.out
  by_cases i : (p:ℤ)∣z
  · exact replace_zero q h (e.dvd_iff.mp (dvd_pow i (by decide))) b
  have d := line_cong (Int.modEq_iff_dvd.mpr (by
    simpa using (dvd_pow_self (p:ℤ) (by decide : 3≠0))) :
    x ≡ x+(p:ℤ)^3 [ZMOD p])
  have o := e.trans (d.norm.sub_left n)
  exact move_critical w h b v (Toric.away_cube o.dvd
    (w.coprime_iff_not_dvd.mpr i).symm (w.coprime_iff_not_dvd.mpr q).symm)
    (fun l => i (w.dvd_of_dvd_pow (o.dvd_iff.mpr l)))

#print axioms ready_away

end Common

end ThreeCubesResearch.NX
