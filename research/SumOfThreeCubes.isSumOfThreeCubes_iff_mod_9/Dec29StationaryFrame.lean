import Dec29StationaryThree

/-! A scaled change of coordinates and the exact nonzero last digit. -/
namespace ThreeCubesResearch.Stationary

variable {m c D P U R T V r t v a b e q X x : ℤ}

theorem transport (hd : 0 < D)
    (hR : |D*r-R| ≤ D*(3*P^4)) (hT : |D*t-T| ≤ D*(9*P^4)) (hV : |D*v-V| ≤ D*(3*P^4))
    (ha : |a| ≤ 7) (hb : |b| ≤ 1) (he : |e| ≤ 49)
    (hX : D*X = a*R + b*T + e*V) (hx : x = a*r + b*t + e*v) :
    |x-X| ≤ 177*P^4 := by
  apply le_of_mul_le_mul_left _ hd
  have hh : D*(x-X) = a*(D*r-R)+b*(D*t-T)+e*(D*v-V) := by
    rw [mul_sub,hX,hx]
    ring
  calc
    _ = |a*(D*r-R)+b*(D*t-T)+e*(D*v-V)| := by
      rw [←hh,abs_mul,abs_of_pos hd]
    _ ≤ |a*(D*r-R)| + |b*(D*t-T)| + |e*(D*v-V)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 7*(D*(3*P^4))+1*(D*(9*P^4))+49*(D*(3*P^4)) := by
      simp only [abs_mul]
      gcongr
    _ = D*(177*P^4) := by ring

theorem expand (hu : 3*U=2+c^3) (hP : (3:ℤ) ∣ P)
    (hc : UnitOne c) (ht : UnitOne t) (hv : UnitOne v)
    (h : m = U*r^3+P^4*(2*r*t^2+3*P^2*(2*c*U*r*v^2+3*P*q))) :
    ∃ w : ℤ, 3*m = (r+P^2*t+c^2*(P^3*v))^3 + (r-P^2*t+c^2*(P^3*v))^3 +
      (c*r-2*(P^3*v))^3 + 3*P^7*w ∧ UnitOne w := by
  obtain ⟨l,hl⟩ := hP
  refine ⟨9*q-2*c^2*t^2*v-3*(2*c^6-8)*v^3*l^2, ?_, ?_⟩
  · rw [h,hl]
    linear_combination (r^3+6*c*r*(3*l)^6*v^2)*hu
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hc.eq,ht.eq,hv.eq,show (3:ZMod 3)=0 by decide,show (9:ZMod 3)=0 by decide]
    simp only [zero_mul,sub_zero]
    decide

#print axioms transport
#print axioms expand

end ThreeCubesResearch.Stationary
