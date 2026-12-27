import Dec27MxSplitFactor

/-! A progression for primitive split factors with a fixed invertible residue. -/
namespace ThreeCubesResearch.GUCone.Approx.Fixed

variable {n D t T a g : ℤ}

theorem seed (n : ℤ) (h : D≠0) : ∃ t : ℤ, IsCoprime D (t^3-n) := by
  obtain ⟨a,b,e,sa,cb⟩ := part n h
  obtain ⟨t,ht,hu⟩ := crt (sa cb) 1 0
  refine ⟨t,?_⟩
  rw [e]
  apply IsCoprime.mul_left
  · exact coprime_mod ((ht.pow 3).sub_right n) (sa ⟨1,1,by ring⟩)
  exact coprime_mod ((hu.pow 3).sub_right n) (by simpa using cb.symm.neg_right)

theorem preserve (ht : IsCoprime D (t^3-n)) (et : T≡t [ZMOD D]) :
    realPart n D T≡t^3-n [ZMOD D] ∧ IsCoprime D (realPart n D T) ∧
    realPart n D T^2-realPart n D T*imagPart D T+imagPart D T^2≡(t^3-n)^2 [ZMOD D] := by
  have ea : realPart n D T≡t^3-n [ZMOD D] := by
    refine Int.ModEq.trans (b:=T^3-n) ?_ ((et.pow 3).sub_right n)
    exact Int.modEq_iff_dvd.mpr ⟨-D^2+3*T*D,by unfold realPart;ring⟩
  have eb : imagPart D T≡0 [ZMOD D] :=
    Int.modEq_zero_iff_dvd.mpr ⟨3*T*(T-D),by unfold imagPart;ring⟩
  exact ⟨ea,coprime_mod ea ht,by simpa using ((ea.pow 2).sub (ea.mul eb)).add (eb.pow 2)⟩

private theorem transfer {x B A : ℤ} (ea : IsCoprime A a) (eg : IsCoprime x g)
    (e : A ≡ B [ZMOD x]) (h : B∣a*g) (na : A≠0) : IsCoprime A x := by
  apply isCoprime_of_dvd _ _ (fun z => na z.1)
  intro d hd _ da dx
  have dc := (coprime_factor ea da).mul_right (coprime_factor eg dx)
  exact hd (dc.isUnit_of_dvd (((e.of_dvd dx).dvd_iff.mp da).trans h))

theorem primitive (h2 : 2∣D) (h3 : 3∣D) (h : IsCoprime D (realPart n D T))
    (e : (D^3-n)*(D^3+n)=a*g) (sa : Supported D a)
    (cg : IsCoprime D g) (et : T ≡ 2*D [ZMOD g]) :
    IsCoprime (realPart n D T) (imagPart D T) := by
  have ca := (sa h).symm
  have na : realPart n D T≠0 := by
    intro z
    exact Int.prime_two.not_isUnit ((coprime_factor h h2).isUnit_of_dvd (z ▸ dvd_zero _))
  have ct := (coprime_mod et ((coprime_factor cg h2).mul_left cg).symm).symm
  have cu : IsCoprime (T-D) g := by
    apply IsCoprime.symm
    apply coprime_mod (et.sub_right D)
    rw [show 2*D-D=D by ring]
    exact cg.symm
  unfold imagPart
  refine (((coprime_factor h h3).symm.mul_right ?_).mul_right h.symm).mul_right ?_
  · refine transfer (B:=D^3-n) ca ct ?_ (by rw [←e];exact dvd_mul_right _ _) na
    exact Int.modEq_iff_dvd.mpr ⟨-T^2+3*D^2,by unfold realPart;ring⟩
  refine transfer (B:= -(D^3+n)) ca cu ?_ (by rw [←e,neg_dvd];exact dvd_mul_left _ _) na
  exact Int.modEq_iff_dvd.mpr ⟨-(T-D)*(T+2*D),by unfold realPart;ring⟩

#print axioms primitive
end ThreeCubesResearch.GUCone.Approx.Fixed
