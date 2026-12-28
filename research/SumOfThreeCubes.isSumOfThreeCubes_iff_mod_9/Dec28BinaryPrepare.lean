import Dec28BinaryInert

/-! Lift the two signed prime powers while preserving all the small-prime data. -/
namespace ThreeCubesResearch.BinaryRoot

variable {n m q b t u r : ℤ}

def target (n q b : ℤ) := n-b^3*q^5*(q-3)

structure Ready (n m q b t : ℤ) : Prop where
  primes : Two n m b q
  marks : Many n m (b*q^2) t
  wild : Three n (b*q^2) t
  root : target n q b ≡ t^3 [ZMOD b^4*q^6]

theorem Two.plug (h : Two n m b q) (a : Many n m b u) (w : Three n b u) :
    ∃ t, Ready n m q b t := by
  have db : b ∣ n-target n q b := ⟨b^2*q^5*(q-3),by unfold target;ring⟩
  have dq : q ∣ n-target n q b := ⟨b^3*q^4*(q-3),by unfold target;ring⟩
  obtain ⟨x,hx⟩ := h.ib.cube db 4 (by decide)
  obtain ⟨y,hy⟩ := h.iq.cube dq 6 (by decide)
  obtain ⟨z,hz,hz'⟩ := NormLift.crt (show IsCoprime (b^4) (q^6) from h.cp.pow) x y
  have he := NormLift.combine h.cp.pow (hx.trans (hz.pow 3)) (hy.trans (hz'.pow 3))
  obtain ⟨t,ht,hu⟩ := NormLift.crt
    (show IsCoprime (9*m) (b^4*q^6) from h.cb.pow_right.mul_right h.cq.pow_right) u z
  have ec : b ≡ b*q^2 [ZMOD 9*m] := by simpa using (h.at_m.symm.pow 2).mul_left b
  have em := dvd_mul_left m (9:ℤ)
  have ew := dvd_mul_right (9:ℤ) m
  exact ⟨t,h,a.move (ec.of_dvd em) (ht.of_dvd em),w.move (ec.of_dvd ew) (ht.of_dvd ew),
    he.trans (hu.pow 3)⟩

theorem Ready.move (h : Ready n m q b t) (e : t ≡ u [ZMOD 9*m*(b^4*q^6)]) :
    Ready n m q b u := by
  have h' := e.of_dvd (dvd_mul_right (9*m) (b^4*q^6))
  exact ⟨h.primes,h.marks.move (Int.ModEq.refl _) (h'.of_dvd (dvd_mul_left m 9)),
    h.wild.move (Int.ModEq.refl _) (h'.of_dvd (dvd_mul_right 9 m)),
    h.root.trans ((e.of_dvd (dvd_mul_left _ _)).pow 3)⟩

theorem prepare (hn : n≠0) (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]))
    {M : ℕ} (hm : ¬(3:ℤ) ∣ M) (P : ℕ) :
    ∃ b, P<b.natAbs ∧ ∀ Q : ℕ, ∃ q t, Q<q.natAbs ∧ Ready n M q b t := by
  obtain ⟨a,u,w,h,hc⟩ := start ha M hm
  have ne : (M:ℤ)≠0 := by omega
  obtain ⟨b,ib,hb,e⟩ := choose hn ne hc P
  refine ⟨b,hb,?_⟩
  intro Q
  obtain ⟨q,g,hq⟩ := choose_q hn ne ib (Spin.coprime_transfer e hc) Q
  have a' := h.move (e.symm.of_dvd (dvd_mul_left _ _)) (Int.ModEq.refl _)
  have w' := w.move (e.symm.of_dvd (dvd_mul_right _ _)) (Int.ModEq.refl _)
  obtain ⟨t,ht⟩ := g.plug a' w'
  exact ⟨q,t,hq,ht⟩

end ThreeCubesResearch.BinaryRoot
