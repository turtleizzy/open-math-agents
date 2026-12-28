import Dec27CRMixedLift

/-! Primitive congruences including arbitrary powers of two and three in the target. -/
namespace ThreeCubesResearch.CRMixed

variable {b n : ℤ}

theorem Plan.at_two (h : Plan n b) (k : ℕ) : At b n 2 k := by
  by_cases he : 2∣n
  · obtain ⟨r,er⟩ := (h.at2 he).dvd
    have hc : ¬2∣3*b^4 := by
      obtain ⟨z,hz⟩ := h.odd
      exact fun d => (show ¬2∣b by omega) (Int.prime_two.dvd_of_dvd_pow
        ((Int.prime_two.dvd_or_dvd d).resolve_left (by decide)))
    obtain ⟨x,hx⟩ := series (d:=0) (a:=8) Nat.prime_two (by decide) (dvd_zero _) hc r k
    refine ⟨4*x,1,?_,fun _ => by decide⟩
    rw [show F b (4*x) 1=B b+8*(8*x^3+0*x^2+3*b^4*x) by unfold F;ring,
      show n=B b+8*r by omega]
    exact (hx.mul_left 8).add_left _
  obtain ⟨x,hx⟩ := Compress.odd_cube he k
  exact ⟨x,0,by simpa [F] using hx,fun d => (he (by simpa using d)).elim⟩

theorem Plan.at_nine (h : Plan n b) (dn : 9∣n) (k : ℕ) : At b n 3 k := by
  have eb := h.at9 dn
  have z : 9∣B b := by
    have v := (eb.pow 6).dvd
    have g := four h.odd
    norm_num at v
    omega
  obtain ⟨r,er⟩ := dvd_sub dn z
  have hc : ¬3∣2*b^4 := by
    unfold Int.ModEq at eb
    exact fun d => (show ¬3∣b by omega) (Int.prime_three.dvd_of_dvd_pow
      ((Int.prime_three.dvd_or_dvd d).resolve_left (by decide)))
  obtain ⟨x,hx⟩ := series (d:=0) (a:=3) Nat.prime_three (by decide) (dvd_zero _) hc r k
  refine ⟨3*x,1,?_,fun _ => by decide⟩
  rw [show F b (3*x) 1=B b+9*(3*x^3+0*x^2+2*b^4*x) by unfold F;ring,
    show n=B b+9*r by omega]
  exact (hx.mul_left 9).add_left _

theorem Plan.at_three (h : Plan n b) (ok : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (k : ℕ) : At b n 3 k := by
  by_cases dn : 9∣n
  · exact h.at_nine dn k
  obtain ⟨s,m,us,g⟩ := BinaryRoot.pair_three ok
  have seed := (g.resolve_left (fun u => dn u.1)).2
  obtain ⟨w,ew⟩ := h.at3 dn
  have z : B b ≡ -2 [ZMOD 9] := by
    have v : 9∣b^6 := ⟨81*w^6,by rw [ew];ring⟩
    have e := four h.odd
    unfold Int.ModEq
    omega
  have u : 9∣6*b^4*m*s^2 := ⟨54*w^4*m*s^2,by rw [ew];ring⟩
  have e : F b m s ≡ n [ZMOD 9] := by
    have f := (((Int.ModEq.refl (m^3)).add (Int.modEq_zero_iff_dvd.mpr u)).add
      (z.mul_right (s^3)))
    apply Int.ModEq.trans f
    rw [show m^3+0+ -2*s^3=m^3-2*s^3 by ring]
    exact seed.symm
  obtain ⟨r,er⟩ := e.dvd
  have hc : ¬3∣4*b^4*m*s+B b*s^2 := by
    have u' : 3∣4*b^4*m*s := ⟨108*w^4*m*s,by rw [ew];ring⟩
    have ub : ¬3∣B b := by unfold Int.ModEq at z;omega
    have us' : ¬3∣B b*s^2 := fun d =>
      us (Int.prime_three.dvd_of_dvd_pow ((Int.prime_three.dvd_or_dvd d).resolve_left ub))
    omega
  have hd : 3∣6*b^4*m+3*B b*s := ⟨2*b^4*m+B b*s,by ring⟩
  obtain ⟨x,hx⟩ := series (a:=3*B b) Nat.prime_three (dvd_mul_right _ _) hd hc r k
  refine ⟨m,s+3*x,?_,fun _ => ?_⟩
  · rw [show F b m (s+3*x)=F b m s+9*(3*B b*x^3+(6*b^4*m+3*B b*s)*x^2+
          (4*b^4*m*s+B b*s^2)*x) by unfold F;ring,
        show n=F b m s+9*r by omega]
    exact (hx.mul_left 9).add_left _
  · norm_num
    omega

#print axioms Plan.at_two
#print axioms Plan.at_three
end ThreeCubesResearch.CRMixed
