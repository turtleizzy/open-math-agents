import Dec27IDOppositeIntegral

/-! At an odd prime dividing n to exponent one or two,
the singular alternative cannot produce integral output. -/
namespace ThreeCubesResearch.ID.Opposite

structure Marker (p n : ℤ) : Prop where
  prime : Prime p
  odd : ¬p∣2
  level : p∣n
  cube : ¬p^3∣n

variable {p n : ℤ}

theorem Marker.avoid {g : ℤ} (b : Marker p n) (h : g^3∣n) : ¬p∣g :=
  fun d => b.cube (dvd_trans (pow_dvd_pow_of_dvd d 3) h)

theorem Marker.mul_cube {r : ℚ} {g u : ℤ} (b : Marker p n)
    (hg : ¬p∣g) (h : ((n*g:ℤ):ℚ)*r^3=u) : p∣u := by
  have hc := (b.prime.coprime_iff_not_dvd.mpr hg).pow_left (m:=3)
  have hd : ¬p∣(r.den:ℤ) := by
    intro d
    exact b.cube (hc.dvd_of_dvd_mul_right
      (dvd_trans (pow_dvd_pow_of_dvd d 3) (den_cube h)))
  have he : u*(r.den:ℤ)^3=(n*g)*r.num^3 := by
    have hz : (r.den:ℚ)≠0 := by exact_mod_cast r.den_ne_zero
    rw [←r.num_div_den] at h
    field_simp at h
    have he' : (u:ℚ)*(r.den:ℚ)^3=((n*g:ℤ):ℚ)*(r.num:ℚ)^3 := by linear_combination -h
    exact_mod_cast he'
  apply (b.prime.coprime_iff_not_dvd.mpr hd).pow_right.dvd_of_dvd_mul_right (z:=(r.den:ℤ)^3)
  rw [he]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left b.level _) _

theorem Marker.nonzero (b : Marker p n) : n≠0 := fun h => b.cube (by rw [h];simp)

theorem Marker.noncube (b : Marker p n) (r : ℚ) : r^3≠(n:ℚ) := by
  intro h
  have hn : (n:ℚ)≠0 := by exact_mod_cast b.nonzero
  apply b.prime.not_dvd_one
  apply b.mul_cube (g:=1) (r:=r⁻¹) b.prime.not_dvd_one
  rw [mul_one,inv_pow,h,Int.cast_one,mul_inv_cancel₀ hn]

theorem Marker.singular (b : Marker p n) {r t : ℚ} {c : ℤ}
    (hd : (t.den:ℤ)^3∣n) (ht : -4*(n:ℚ)*r^3=t)
    (h : (c:ℚ)^3=n*(1+3*t-2*t^2)) : False := by
  let g : ℤ := t.den
  let u := t.num
  have hg : ¬p∣g := b.avoid hd
  have hz : (g:ℚ)≠0 := by unfold g;exact_mod_cast t.den_ne_zero
  have hu : (u:ℚ)=t*g := (div_eq_iff hz).mp (by unfold g u;push_cast;exact t.num_div_den)
  have hp : ¬p∣-4*g := by
    rw [b.prime.dvd_mul]
    rintro (d|d)
    · rw [dvd_neg,show (4:ℤ)=2^2 by decide] at d
      exact b.odd (b.prime.dvd_of_dvd_pow d)
    exact hg d
  have hpu : p∣u := by
    apply b.mul_cube (r:=r) hp
    push_cast
    linear_combination (g:ℚ)*ht-hu
  have he : c^3*g^2=n*(g^2+3*u*g-2*u^2) := by
    have he' : (c:ℚ)^3*(g:ℚ)^2=n*((g:ℚ)^2+3*(u:ℚ)*g-2*(u:ℚ)^2) := by
      rw [hu]
      linear_combination (g:ℚ)^2*h
    exact_mod_cast he'
  have hc : p∣c := by
    have hv : p∣c^3*g^2 := he.symm ▸ (dvd_mul_of_dvd_left b.level (g^2+3*u*g-2*u^2))
    exact b.prime.dvd_of_dvd_pow ((b.prime.dvd_mul.mp hv).resolve_right
      (fun d => hg (b.prime.dvd_of_dvd_pow d)))
  have hw : ¬p∣g^2+3*u*g-2*u^2 := by
    rintro ⟨k,hk⟩
    obtain ⟨i,hi⟩ := hpu
    apply hg
    apply b.prime.dvd_of_dvd_pow (n:=2)
    exact ⟨k-i*(3*g-2*u),by linear_combination hk-(3*g-2*u)*hi⟩
  apply b.cube
  apply (b.prime.coprime_iff_not_dvd.mpr hw).pow_left.dvd_of_dvd_mul_right
  rw [←he]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hc 3) _

#print axioms Marker.mul_cube
#print axioms Marker.noncube
#print axioms Marker.singular

end ThreeCubesResearch.ID.Opposite
