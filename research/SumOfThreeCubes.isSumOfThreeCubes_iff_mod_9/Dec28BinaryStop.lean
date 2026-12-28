import Dec28BinaryMinus

/-! Even split moduli admit whole progressions of locally successful shifts with no integer root. -/
namespace ThreeCubesResearch.BinaryRoot

open CRSplit

variable {n m q b t r l : ℤ}

theorem far (hb : 4≤|b|) (hq : 64*|b|<q) (hn : |n|<q)
    (e : n=t^3+b^3*q^5*(q+3*r)) (hr : r ≡ -1 [ZMOD b*q]) :
    3*q≤|r| := by
  have h : -1-r≠0 := by
    intro z
    rw [show r = -1 by omega] at e
    exact minus_one_impossible hb hq hn t e
  have a := Int.le_of_dvd (abs_pos.mpr h) ((abs_dvd_abs ..).mpr hr.dvd)
  have hq' : 0<q := by omega
  rw [abs_mul,abs_of_pos hq'] at a
  have s := abs_sub (-1:ℤ) r
  norm_num at s
  have j := mul_le_mul_of_nonneg_right hb hq'.le
  omega

theorem no_marked_shift (hb : 4≤|b|) (hq : 64*|b|<q) (hn : |n|<q)
    (e : n=t^3+b^3*q^5*(q+3*r)) (hr : r ≡ -1 [ZMOD b*q])
    (h : l≠0 ∨ r∣q*l-2) (w : ℤ) : rem q r l ≠ w^3 := by
  have g := far hb hq hn e hr
  have hp : 0<q := by omega
  have a : l ≠ 0 := by
    intro z
    have d := h.resolve_left (not_not.mpr z)
    have d' : r ∣ 2 := by simpa [z] using d
    have v := Int.le_of_dvd (by decide : (0:ℤ)<2) ((abs_dvd ..).mpr d')
    omega
  refine no_large_shift ?_ ?_ a w
  all_goals rw [abs_of_pos hp];omega

theorem local_without_cube (hn : n≠0) (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    (M : ℕ) (hM : 0<M) (P : ℕ) : ∃ b : ℤ, P<b.natAbs ∧ Inert n b ∧
      ∀ Q : ℕ, ∃ q t r l : ℤ, Q<q ∧ Split q ∧ P<r.natAbs ∧
        IsCoprime q r ∧ Test n M q b r t l ∧
        (∀ w : ℤ, rem q r l ≠ w^3) := by
  obtain ⟨m,cv⟩ := cover hM
  obtain ⟨b,hb,ib,h⟩ := prepare_both hn ha cv.1 (P+4)
  have ab' := Int.natCast_natAbs b
  have an' := Int.natCast_natAbs n
  have ab : 4 ≤ |b| := by omega
  refine ⟨b,by omega,ib,fun Q => ?_⟩
  obtain ⟨q,t,hq,s,a⟩ := (h (Q+64*b.natAbs+n.natAbs)).1
  obtain ⟨r,c,hr⟩ := a.chart cv.1
  obtain ⟨l,f⟩ := c.fit
  have ar' := Int.natCast_natAbs r
  have e : 64*|b|<q := by omega
  have en : |n|<q := by omega
  have g := far ab e en c.eq hr
  exact ⟨q,t,r,l,by omega,s,by omega,c.unit.of_isCoprime_of_dvd_left (dvd_mul_left ..),
    ⟨eq_of_chart c.eq _,fun p hp d => c.local_fit f (cv.include_prime hp.out d)⟩,
    no_marked_shift ab e en c.eq hr (Or.inr f.2.1)⟩

#print axioms no_marked_shift
#print axioms local_without_cube

end ThreeCubesResearch.BinaryRoot
