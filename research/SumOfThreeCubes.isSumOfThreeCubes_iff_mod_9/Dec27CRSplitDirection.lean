import Dec27CRSplitBranch

/-! Simultaneously prescribing the cubic residual and one conjugate branch. -/

namespace ThreeCubesResearch.CRSplit

variable {m K B C D t z a j b : ℤ} {p : ℕ}

structure Direction (m K B z t : ℤ) (p : ℕ) (a j b : ℤ) (k : ℕ) : Prop where
  denom : ¬(p:ℤ) ∣ B
  root : z ≡ a [ZMOD p]
  value : m^2*z^3-3 ≡ b [ZMOD (p:ℤ)^(k+1)]
  left : (p:ℤ) ∣ side m K B z t j
  right : ¬(p:ℤ) ∣ side m K B z t (-j)

theorem side_congr {u v n : ℤ} (hz : z ≡ a [ZMOD n]) (ht : t ≡ u [ZMOD n]) :
    side m K B z t v ≡ side m K B a u v [ZMOD n] := by
  have h := hz.sub_right K
  exact ((h.mul_left (3*m^2*K^2)).add_left (2*B)).add
    (((ht.mul_left m).mul h).mul_left v)

theorem Chart.direct (c : Chart m 1 K B C D t z) (hp : p.Prime) (hs : p%3=1)
    (ha : (p:ℤ)∣m^2*a^3-3) (hj : (p:ℤ)∣j^2+3) (good : Good m K p a)
    (hb : (p:ℤ)∣b) (k : ℕ) :
    ∃ r₀ : ℤ, ∀ r : ℤ, r ≡ r₀ [ZMOD (p:ℤ)^(k+1)] →
      Direction m K B (val D t z r) (t+D*r) p a j b k := by
  obtain ⟨cp,u,hu,eu,s₁,s₂⟩ := c.branch hp hs ha hj good
  obtain ⟨x,hx,ex⟩ := lift_cubic hp hs ha hb k
  have e : (p:ℤ) ∣ 3*u^2-(D*x-C) :=
    (((hx.mul_left D).sub_right C).sub_left (3*u^2)).dvd_iff.mpr eu
  obtain ⟨w,hw,ew⟩ := lift_three_square hp hs hu e k
  let n := (p:ℤ)^(k+1)
  have hd : (p:ℤ) ∣ n := dvd_pow_self _ (by omega)
  have cn : IsCoprime n D := cp.pow_left
  obtain ⟨q,v,ev⟩ := cn
  refine ⟨v*(w-t),?_⟩
  intro r hr
  have wt : t+D*r ≡ w [ZMOD n] := by
    apply ((hr.mul_left D).add_left t).trans
    exact Int.modEq_iff_dvd.mpr ⟨q*(w-t),by linear_combination -(w-t)*ev⟩
  have vz : val D t z r ≡ x [ZMOD n] := by
    have he : C+3*w^2 ≡ D*x [ZMOD n] := by
      apply Int.ModEq.symm
      apply Int.modEq_iff_dvd.mpr
      convert ew using 1
      ring
    have h : D*val D t z r ≡ D*x [ZMOD n] := by
      rw [(c.move r).e]
      exact (((wt.pow 2).mul_left 3).add_left C).trans he
    apply Int.modEq_iff_dvd.mpr
    apply (show IsCoprime n D from cp.pow_left).dvd_of_dvd_mul_left
    rw [mul_sub]
    exact h.dvd
  have hz := (vz.of_dvd hd).trans hx
  have ht := (wt.of_dvd hd).trans hw
  have den : ¬(p:ℤ) ∣ B := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,c.s.e]
    simpa using good.1
  refine ⟨den,hz,?_,(side_congr hz ht).dvd_iff.mpr s₁,mt (side_congr hz ht).dvd_iff.mp s₂⟩
  exact (((vz.pow 3).mul_left (m^2)).sub_right 3).trans
    (Int.ModEq.symm (Int.modEq_iff_dvd.mpr ex))

/-- Any finite set of split primes with chosen cubic roots can have
independent prescribed positive-depth residuals and conjugate branches. -/
theorem prescribed (hm : 0<m) (h3 : ¬3 ∣ m) (M : ℕ) (T : ℕ → Prop)
    (a j b : ℕ → ℤ) (k : ℕ → ℕ)
    (h : ∀ p : ℕ, p.Prime → p≤M → T p → p%3=1 ∧ (p:ℤ)∣m^2*(a p)^3-3 ∧
      (p:ℤ)∣(j p)^2+3 ∧ (p:ℤ)∣b p) (L : ℤ) :
    ∃ K B C D t z : ℤ, Chart m 1 K B C D t z ∧ L<z ∧
      (∀ p : ℕ, p.Prime → p≤M → T p → Direction m K B z t p (a p) (j p) (b p) (k p)) ∧
      (∀ p : ℕ, p.Prime → (p:ℤ)∣m^2*z^3-3 → p%3=1 ∧ (p>M ∨ T p)) := by
  obtain ⟨K,B,C,D,t,z,c,g⟩ := select_chart hm h3 M T a (fun p hp hl ht =>
    ⟨(h p hp hl ht).1,(h p hp hl ht).2.1⟩)
  let Q (p : ℕ) (r : ℤ) := Direction m K B (val D t z r) (t+D*r) p (a p) (j p) (b p) (k p)
  have q (p : ℕ) (hp : p.Prime) (hl : p≤M) (ht : T p) :
      ∃ w : ℤ, ∃ e : ℕ, ∀ r : ℤ, r ≡ w [ZMOD (p:ℤ)^e] → Q p r := by
    obtain ⟨hs,ha,hj,hb⟩ := h p hp hl ht
    obtain ⟨w,hw⟩ := c.direct hp hs ha hj (g p hp hl ht) hb (k p)
    exact ⟨w,k p+1,hw⟩
  obtain ⟨r,hr,d,sp⟩ := c.specialize h3 M T Q (fun p hp hl ht => (h p hp hl ht).1) q L
  exact ⟨K,B,C,D,_,_,c.move r,hr,d,sp⟩

#print axioms Chart.direct
#print axioms prescribed

end ThreeCubesResearch.CRSplit
