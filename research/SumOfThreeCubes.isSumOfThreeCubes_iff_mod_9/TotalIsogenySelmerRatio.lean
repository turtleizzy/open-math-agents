import NonzeroTotalRankDensity

/-! The quotient by the boundary subgroup of order three on a sum plane. -/
namespace ThreeCubesResearch.TotalIsogenySelmerRatio

/-- The discriminant of the quotient interchanges the two multiplicities. -/
theorem quotient_invariants (u k : ℤ) :
    let b₂ := u^2
    let b₄ := 2*(-5*u*k)+u*k
    let b₆ := k^2+4*(-k*(u^3+7*k))
    let b₈ := u^2*(-k*(u^3+7*k))-u*k*(-5*u*k)-(-5*u*k)^2
    b₂^2-24*b₄=u*(u^3+216*k) ∧
      -b₂^2*b₈-8*b₄^3-27*b₆^2+9*b₂*b₄*b₆=k*(u^3-27*k)^3 := by
  dsimp
  constructor <;> ring

/-- Away from `6n`, a prime on either bad divisor is a unit on the other. -/
theorem common_bad {p s k n : ℤ} (hk : 3*k=s^3-n)
    (hp : Prime p) (two : ¬p∣2) (pk : p∣k) (pl : p∣(2*s)^3-27*k) : p∣n := by
  have h : p∣(2*s)^3 := by
    simpa using dvd_add pl (dvd_mul_of_dvd_right pk 27)
  have ps := (hp.dvd_mul.mp (hp.dvd_of_dvd_pow h)).resolve_left two
  have ps3 : p∣s^3 := dvd_trans ps (dvd_pow_self s (by decide : 3≠0))
  have both := dvd_sub ps3 (dvd_mul_of_dvd_right pk 3)
  rwa [show s^3-3*k=n by omega] at both

/-- A finite inequality used when passing from the isogeny Selmer group
to the 3-torsion in the Tate–Shafarevich group. -/
theorem dual_sha_lower {left right rank rationalTorsion sha err count : ℤ}
    (ratio : count ≤ right-left+err) (nonneg : 0 ≤ left)
    (kummer : right ≤ rank+rationalTorsion+sha) :
    count-rank-rationalTorsion-err ≤ sha := by omega

end ThreeCubesResearch.TotalIsogenySelmerRatio
