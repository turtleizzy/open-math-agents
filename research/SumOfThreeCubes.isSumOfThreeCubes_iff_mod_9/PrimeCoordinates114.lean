import AllPrimeClasses114
import CubicCancellation

/-! The prime denominator in every unit progression can be retained in
each of the three coordinates. The explicit endpoint inequality for
each numerator gives a uniform bound on its common factors with the
denominator. -/
namespace ThreeCubesResearch.PrimeCoordinates114

open CubicPath TangentPencil PrimeDenominatorForms CubicValueCRT

theorem controlled (i : Fin 9) :
    ∃ R : ℤ, R≠0 ∧ ∀ u v : ℤ, IsCoprime u v → ∃ W : Point ℤ,
      W 3=value (PrimeFamilies114.family i) u v ∧ On 114 W ∧
      ∀ (j : Fin 3) (k : ℤ), k∣W 3 → k∣W j.castSucc → k∣R := by
  obtain ⟨⟨ha,hcop,hirr,_⟩,A,B,C,D,hA,hB,hC,hD,hon,hsep⟩ := PrimeFamilies114.family_verified i
  have hcommon (j : Fin 3) : IsCoprime (CubicCancellation.coordinates A B C D 3)
      (CubicCancellation.coordinates A B C D j.castSucc) := by
    apply CubicCancellation.endpoint_coprime (hA ▸ ha) (hA ▸ hD ▸ hcop) _ (hsep j)
    rwa [hA,hB,hC,hD]
  obtain ⟨R,hR,bounds⟩ := CubicCancellation.bound_of_coordinates A B C D (hA ▸ ha) hcommon
  refine ⟨R,hR,fun u v huv => ⟨atBinary A B C D u v,?_,hon u v,?_⟩⟩
  · simp only [atBinary,value,form,hA,hB,hC,hD]
  · exact fun j k hk hj => bounds u v k huv hk j hj

theorem prime_coordinates (pv : PrimeDenominatorClasses.TranslatedPrimeValues)
    {M : ℕ} (hm : M≠0) {r : ℤ} (hr : IsCoprime (M:ℤ) r) (L : ℕ) :
    ∃ (p : ℕ) (x y z : ℤ), p.Prime ∧ L<p ∧ (p:ZMod M)=r ∧
      x^3+y^3+z^3=114*(p:ℤ)^3 ∧ ¬(p:ℤ)∣x ∧ ¬(p:ℤ)∣y ∧ ¬(p:ℤ)∣z := by
  obtain ⟨i,u,v,hd⟩ := AllPrimeClasses114.all_units M hm r hr
  obtain ⟨ha,hcop,hirr,_⟩ := PrimeFamilies114.certified i
  obtain ⟨R,hR,bounds⟩ := controlled i
  have hr' := transfer_coprime hr hd
  obtain ⟨p,x,y,hp,hl,hclass,he⟩ := PrimeDenominatorClasses.prime_at_residue pv ha hcop hirr
    M hm u v hr' (max L R.natAbs)
  have eqn := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).2 hd
  push_cast at eqn
  obtain ⟨W,hw,point,bd⟩ := bounds x y (CubicCancellation.prime_parameters hp he)
  have hden : W 3=(p:ℤ) := hw.trans he
  unfold On at point
  rw [hden] at point
  have reduced (j : Fin 3) : ¬(p:ℤ)∣W j.castSucc := by
    intro bad
    have hdp : (p:ℤ)∣W 3 := hden ▸ dvd_refl _
    have dv := bd j p hdp bad
    have hn : p∣R.natAbs := by simpa using Int.natAbs_dvd_natAbs.2 dv
    exact (not_le_of_gt ((le_max_right L R.natAbs).trans_lt hl))
      (Nat.le_of_dvd (Int.natAbs_pos.2 hR) hn)
  exact ⟨p,W 0,W 1,W 2,hp,(le_max_left _ _).trans_lt hl,
    hclass.trans (sub_eq_zero.1 eqn).symm,point,reduced 0,reduced 1,reduced 2⟩

end ThreeCubesResearch.PrimeCoordinates114
