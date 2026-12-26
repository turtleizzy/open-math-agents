import Dec26LiftRow

/-! If the two equations hold to sufficient precision at a chosen
set of primes, they lift exactly over the integers. No preliminary
solution is needed at the other primes of the determinant. -/
namespace ThreeCubesResearch.NormLift

variable {n m a b c d u v k j g : ℤ}

theorem new_norm (hj : j≠0) (hc : IsCoprime j (6*n)) :
    ∃ x y, n*form x y ≡ 1 [ZMOD j] := by
  have ha : (j.natAbs:ℤ) ∣ j := Int.natAbs_dvd_natAbs.mp (by simp)
  obtain ⟨x,y,h⟩ := new_norm_nat j.natAbs (Int.natAbs_ne_zero.mpr hj)
    (hc.of_isCoprime_of_dvd_left ha)
  exact ⟨x,y,h.of_dvd Int.dvd_natAbs_self⟩

theorem patch (hm : m*j≠0) (hc : IsCoprime m j) (hn : IsCoprime j (6*n))
    (ht : a*d-b*c=k*j) (h : row n u v a b c d ≡ 1 [ZMOD m])
    (h' : tail u v a b c d ≡ 0 [ZMOD m]) :
    ∃ U V A B C D : ℤ,
      A*D-B*C ≡ k*j [ZMOD m*j] ∧ row n U V A B C D ≡ 1 [ZMOD m*j] ∧
      tail U V A B C D ≡ 0 [ZMOD m*j] ∧
      u ≡ U [ZMOD m] ∧ v ≡ V [ZMOD m] ∧ a ≡ A [ZMOD m] ∧ b ≡ B [ZMOD m] ∧
      c ≡ C [ZMOD m] ∧ d ≡ D [ZMOD m] := by
  obtain ⟨x,y,hxy⟩ := new_norm (mul_ne_zero_iff.mp hm).2 hn
  obtain ⟨U,hu,eu⟩ := crt hc u 0
  obtain ⟨V,hv,ev⟩ := crt hc v 0
  obtain ⟨A,ha,ea⟩ := crt hc a 0
  obtain ⟨B,hb,eb⟩ := crt hc b 0
  obtain ⟨C,hh,ec⟩ := crt hc c x
  obtain ⟨D,hd,ed⟩ := crt hc d y
  refine ⟨U,V,A,B,C,D,combine hc ?_ ?_,combine hc
    ((row_congr hu hv ha hb hh hd).symm.trans h) ?_,combine hc
    ((tail_congr hu hv ha hb hh hd).symm.trans h') ?_,hu,hv,ha,hb,hh,hd⟩
  · rw [←ht]
    exact ((ha.mul hd).sub (hb.mul hh)).symm
  · refine ((ea.mul ed).sub (eb.mul ec)).symm.trans ?_
    rw [zero_mul,zero_mul,sub_zero]
    exact (Int.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)).symm
  · refine (row_congr eu ev ea eb ec ed).symm.trans ?_
    simpa [row,bil] using hxy
  · refine (tail_congr eu ev ea eb ec ed).symm.trans ?_
    simp [tail,bil,form]

theorem strong_lift (hm : m≠0) (hc : IsCoprime j (3*m*k)) (hn : IsCoprime j (6*n))
    (hg : a*d-b*c≠0) (ht : a*d-b*c=k*j)
    (h : row n u v a b c d ≡ 1 [ZMOD 3*m*k]) (h' : tail u v a b c d ≡ 0 [ZMOD 3*m*k]) :
    ∃ U V A B C D : ℤ, A*D-B*C=a*d-b*c ∧ row n U V A B C D=1 ∧ tail U V A B C D=0 ∧
      u ≡ U [ZMOD m] ∧ v ≡ V [ZMOD m] ∧ a ≡ A [ZMOD m] ∧ b ≡ B [ZMOD m] ∧
      c ≡ C [ZMOD m] ∧ d ≡ D [ZMOD m] := by
  rw [ht] at hg ⊢
  have hmj := mul_ne_zero (mul_ne_zero (by decide : (3:ℤ)≠0) hm) hg
  obtain ⟨U,V,A,B,C,D,he,h1,h2,hu,hv,ha,hb,hc',hd⟩ :=
    patch (by rw [mul_assoc (3*m)];exact hmj) hc.symm hn ht h h'
  rw [mul_assoc (3*m)] at he h1 h2
  obtain ⟨U',V',A',B',C',D',e,e1,e2,eu,ev,ea,eb,ec,ed⟩ := lift_residue hmj he h1 h2
  have dd : m ∣ 3*m*k := ⟨3*k,by ring⟩
  exact ⟨U',V',A',B',C',D',e,e1,e2,(hu.of_dvd dd).trans eu,(hv.of_dvd dd).trans ev,
    (ha.of_dvd dd).trans ea,(hb.of_dvd dd).trans eb,(hc'.of_dvd dd).trans ec,
    (hd.of_dvd dd).trans ed⟩

#print axioms strong_lift

end ThreeCubesResearch.NormLift
