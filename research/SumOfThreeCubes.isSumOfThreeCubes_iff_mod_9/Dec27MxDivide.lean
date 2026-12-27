import Dec27MxFlex

/-! Carrying a congruence through a division. The primes of the prescribed
part may also divide the modulus. Each division spends that part once. -/
namespace ThreeCubesResearch.GUCone.Approx

variable {A P B D u U E N : ℤ}

theorem divide (hA : A≠0) (hc : IsCoprime N u) (hP : IsCoprime A P)
    (hD : IsCoprime A (D*E)) (hp : P∣B)
    (hd : D*(A*P) ≡ A*u [ZMOD A*N])
    (hb : D*E*B ≡ A*u*U [ZMOD A*N]) :
    ∃ v : ℤ, A*P*v=B ∧ E*v ≡ U [ZMOD N] := by
  have ha : A∣B := by
    apply hD.dvd_of_dvd_mul_left
    exact (hb.of_dvd (dvd_mul_right _ _)).dvd_iff.mpr
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  obtain ⟨v,hv⟩ := hP.mul_dvd ha hp
  refine ⟨v,hv.symm,cancel_factor hA hc ?_⟩
  rw [hv,show D*E*(A*P*v)=D*(A*P)*(E*v) by ring] at hb
  exact (hd.symm.mul_right _).trans hb

variable {n k q x y z g r v H K Q R V Z : ℤ}

theorem first_mod (o : Flex (D^3*n) K Q Z R V)
    (hz : D*z ≡ Z [ZMOD N]) (hk : D^3*k ≡ K [ZMOD N]) :
    D^2*D*(z^3+n+3*k) ≡ Q*R [ZMOD N] := by
  rw [o.first]
  refine (from_eq ?_).trans (((hz.pow 3).add_right _).add (hk.mul_left _))
  ring

theorem second_mod (o : Flex (D^3*n) K Q Z R V)
    (hz : D*z ≡ Z [ZMOD N]) (hr : D*r ≡ R [ZMOD N]) (hq : D^2*q ≡ Q [ZMOD N]) :
    D^2*(r^2+3*r*z-q) ≡ 3*V [ZMOD N] := by
  rw [o.second]
  refine (from_eq ?_).trans (((hr.pow 2).add ((hr.mul_left 3).mul hz)).sub hq)
  ring

theorem divide_three (h3 : (3:ℤ)∣N) (hd : IsCoprime N D)
    (h : D^2*B ≡ 3*V [ZMOD 3*N]) :
    ∃ v : ℤ, 3*v=B ∧ D^2*v≡V [ZMOD N] := by
  have ha : 3∣B :=
    (coprime_factor hd h3).pow_right.dvd_of_dvd_mul_left
      ((h.of_dvd (dvd_mul_right _ _)).dvd_iff.mpr (dvd_mul_right _ _))
  obtain ⟨v,ev⟩ := ha
  refine ⟨v,ev.symm,Int.ModEq.mul_left_cancel' (by decide : (3:ℤ)≠0) ?_⟩
  rwa [ev,show D^2*(3*v)=3*(D^2*v) by ring] at h

theorem norm_mod (hH : K*H=Norm (Z+R) Z V)
    (hz : D*z ≡ Z [ZMOD N]) (hr : D*r ≡ R [ZMOD N]) (hv : D^2*v ≡ V [ZMOD N]) :
    D^3*D*Norm (z+r) z v ≡ K*H [ZMOD N] := by
  rw [hH]
  unfold Norm
  have hg := hz.add hr
  refine (from_eq ?_).trans (((hv.pow 2).sub ((hv.mul hg).mul hz)).add ((hg.mul hz).pow 2))
  ring

end ThreeCubesResearch.GUCone.Approx
