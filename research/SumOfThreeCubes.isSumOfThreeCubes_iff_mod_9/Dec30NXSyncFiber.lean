import Dec30NXSyncExtend

/-! Choosing an integral point whose norm coordinate has a prescribed Eisenstein divisor. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Sync

variable {m n B S s : ℤ} {X T R : Eis}

theorem fiber (hb : B≠0) (hb3 : 3*n∣B) (hm : m≠0) (c : IsCoprime B m)
    (sz : Bound B 2 S) (sk : Bound B 1 X.norm) (q : S^3+X.norm ≡ n [ZMOD B^25])
    (a : Image (B^30) n X)
    (j : IsCoprime T.norm m) (e : s^3+T.norm ≡ n [ZMOD m])
    (r : EqE (B^25) 1 R) (u : IsCoprime R.norm m) (d : Admits n R.norm) (H : ℤ) :
    ∃ Y : Eis, ∃ z : ℤ, EqE B X Y ∧ EqE m T (R*Y) ∧ S ≡ z [ZMOD B] ∧ s ≡ z [ZMOD m] ∧
      z^3+(R*Y).norm=n ∧ H < |z| := by
  obtain ⟨r₀,u₀,s₀,d₀,w₀⟩ := trim hm s
  have e₀ : T.norm ≡ n-(r₀*u₀)^3 [ZMOD m] := by
    obtain ⟨v,j₀⟩ := (e.sub (s₀.pow 3)).dvd
    exact Int.modEq_iff_dvd.mpr ⟨v,by linear_combination j₀⟩
  obtain ⟨T',i₀,p'⟩ := norm_refine j e₀ 25
  obtain ⟨U,l,o⟩ := quotient (u.pow_right (n:=25)) (transfer j i₀).pow_right
  obtain ⟨V,p,b,g⟩ := realize₂ a hb hb3 hm c (restrict o (dvd_refl _) (dvd_pow_self _ (by decide)))
  have i : EqE (B^25) X (R*V) := by simpa using r.mul p
  have m25 : EqE (m^25) T' (R*V) := l.symm.trans (b.mul_left _)
  have m1 : EqE m T (R*V) := i₀.trans (m25.of_dvd (dvd_pow_self _ (by decide)))
  have g' : Good (B*m) n (R*V).norm := by
    intro p hp v t
    rw [map_mul] at t
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd t with j|j
    · exact d p hp j
    exact g p hp v j
  have k : Bound B 1 (R*V).norm := by
    intro p hp v t
    exact sk p hp v ((i.norm.of_dvd ((pow_dvd_pow_of_dvd v (1+1)).trans
      (pow_dvd_pow _ (by decide)))).dvd_iff.mpr t)
  obtain ⟨A,z,h,f,v,y,z'⟩ := extend hb hb3 hm c sz k (by simpa using q.sub i.norm)
    g' (transfer j m1) (s:=r₀*u₀)
    ⟨r₀,u₀,rfl,d₀.trans (dvd_pow_self _ (by decide)),w₀⟩
    (by simpa [sub_sub_cancel] using (p'.symm.trans m25.norm).sub_left n) H
  refine ⟨V*A,z,?_,?_,f,s₀.trans v,by rw [←mul_assoc,map_mul _ (R*V),y],z'⟩
  · simpa using ((p.of_dvd (dvd_pow_self _ (by decide))).mul (h.of_dvd (dvd_mul_right _ _)))
  simpa [mul_assoc] using m1.mul (h.of_dvd (dvd_mul_left _ _))

#print axioms fiber

end Sync

end ThreeCubesResearch.NX
