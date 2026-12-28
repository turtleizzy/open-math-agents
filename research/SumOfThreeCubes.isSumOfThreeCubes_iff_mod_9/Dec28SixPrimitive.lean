import Dec28SixAxis

/-! Coprime inputs produce a primitive integer triple. -/
namespace ThreeCubesResearch.Sixth

variable {n j c d : ℤ}

theorem primitive (h : IsCoprime c d) :
    Compress.Primitive (A n j*d-c*B n j^2) (-A n j*d-c*B n j^2)
      (B n j*d+c*A n j^2) := by
  intro p hp dx dy dz
  have hh := Nat.prime_iff_prime_int.mp hp
  apply hh.not_isUnit
  by_cases dv : (p:ℤ)∣B n j
  · have ha : ¬(p:ℤ)∣A n j :=
      fun u => hh.not_isUnit ((row_unit n j).isUnit_of_dvd' u dv)
    have hc : (p:ℤ)∣c*A n j^2 := by
      simpa using dvd_sub dz (dvd_mul_of_dvd_left dv d)
    have hd : (p:ℤ)∣A n j*d := by
      simpa using dvd_add dx (dvd_mul_of_dvd_right (dvd_pow dv (by decide : 2≠0)) c)
    exact h.isUnit_of_dvd' ((hh.dvd_or_dvd hc).resolve_right
      (fun u => ha (hh.dvd_of_dvd_pow u))) ((hh.dvd_or_dvd hd).resolve_left ha)
  have hcb : (p:ℤ)∣c*B n j^2 := by
    by_cases de : (p:ℤ)∣2
    · have ha : (p:ℤ)∣A n j :=
        dvd_trans de ⟨1134*T n j,by unfold A;ring⟩
      simpa using dvd_sub (dvd_mul_of_dvd_left ha d) dx
    have hh' : (p:ℤ)∣2*(c*B n j^2) := by
      rw [show 2*(c*B n j^2)= -(A n j*d-c*B n j^2+(-A n j*d-c*B n j^2)) by ring]
      exact dvd_neg.mpr (dvd_add dx dy)
    exact (hh.dvd_or_dvd hh').resolve_left de
  have hc := (hh.dvd_or_dvd hcb).resolve_right (fun u => dv (hh.dvd_of_dvd_pow u))
  have hd : (p:ℤ)∣B n j*d := by
    have v : (p:ℤ)∣c*A n j^2 := dvd_mul_of_dvd_left hc _
    simpa only [add_sub_cancel_right] using dvd_sub dz v
  exact h.isUnit_of_dvd' hc ((hh.dvd_or_dvd hd).resolve_left dv)

#print axioms primitive

end ThreeCubesResearch.Sixth
