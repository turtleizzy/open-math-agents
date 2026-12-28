import Dec28BinarySplit

/-! The two types of auxiliary modulus can use the same signed prime. -/
namespace ThreeCubesResearch.BinaryRoot

open CRSplit

variable {n m b q : ℤ}

theorem choose_split (hn : n≠0) (hm : m≠0) (ib : Inert n b)
    (cb : IsCoprime (9*m) b) (P : ℕ) :
    ∃ q, Two n m b q ∧ P < q ∧ Split q := by
  let d : ℤ := 9*m*b*(P+1)
  have hb := ib.prime.ne_zero
  have hd : d≠0 := by unfold d;positivity
  have he : splitMod n d ≡ 1 [ZMOD d] :=
    Int.modEq_iff_dvd.mpr ⟨-1728*n^2*d^5,by unfold splitMod;ring⟩
  have e := he.of_dvd (dvd_mul_right (9*m*b) ((P:ℤ)+1))
  have am := e.of_dvd (dvd_mul_right (9*m) b)
  have ab := e.of_dvd (dvd_mul_left b (9*m))
  refine ⟨splitMod n d,⟨ib,split_liftable _ _,cb,Spin.coprime_transfer am isCoprime_one_right,
    Spin.coprime_transfer ab isCoprime_one_right,am,ab⟩,?_,split_support _ _⟩
  have dv : (P:ℤ)+1 ∣ 4*n*d^3 :=
    dvd_mul_of_dvd_right (dvd_trans (dvd_mul_left _ (9*m*b)) (dvd_pow_self d (by decide : 3≠0))) _
  have hh := Int.le_of_dvd (show 0 < (4*n*d^3)^2 by positivity)
    (dvd_trans dv (dvd_pow_self _ (by decide : 2≠0)))
  exact lt_trans (by omega) (split_large n d)

theorem choose_inert (hn : n≠0) (hm : m≠0) (ib : Inert n b)
    (cb : IsCoprime (9*m) b) (P : ℕ) :
    ∃ q, Two n m b q ∧ P<q.natAbs ∧ Inert n q := by
  obtain ⟨q,iq,hp,hq⟩ := choose hn (mul_ne_zero hm ib.prime.ne_zero)
    (isCoprime_one_right (x:=9*(m*b))) P
  rw [←mul_assoc] at hq
  have am := hq.of_dvd (dvd_mul_right (9*m) b)
  have ab := hq.of_dvd (dvd_mul_left b (9*m))
  exact ⟨q,⟨ib,⟨iq.prime.ne_zero,iq.cube⟩,cb,Spin.coprime_transfer am isCoprime_one_right,
    Spin.coprime_transfer ab isCoprime_one_right,am,ab⟩,hp,iq⟩

theorem prepare_both (hn : n≠0) (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    {M : ℕ} (hm : ¬(3:ℤ) ∣ M) (P : ℕ) :
    ∃ b, P<b.natAbs ∧ Inert n b ∧ ∀ Q : ℕ,
      (∃ q t : ℤ, Q<q ∧ Split q ∧ Ready n M q b t) ∧
      (∃ q t, Q<q.natAbs ∧ Inert n q ∧ Ready n M q b t) := by
  obtain ⟨a,u,w,h,hc⟩ := start ha M hm
  have ne : (M:ℤ)≠0 := by omega
  obtain ⟨b,ib,hb,e⟩ := choose hn ne hc P
  refine ⟨b,hb,ib,?_⟩
  intro Q
  obtain ⟨q,g,hq,s⟩ := choose_split hn ne ib (Spin.coprime_transfer e hc) Q
  have a' := h.move (e.symm.of_dvd (dvd_mul_left _ _)) (Int.ModEq.refl _)
  have w' := w.move (e.symm.of_dvd (dvd_mul_right _ _)) (Int.ModEq.refl _)
  obtain ⟨t,ht⟩ := g.plug a' w'
  obtain ⟨v,g',hv,i⟩ := choose_inert hn ne ib (Spin.coprime_transfer e hc) Q
  obtain ⟨u,hu⟩ := g'.plug a' w'
  exact ⟨⟨q,t,hq,s,ht⟩,⟨v,u,hv,i,hu⟩⟩

#print axioms prepare_both

end ThreeCubesResearch.BinaryRoot
