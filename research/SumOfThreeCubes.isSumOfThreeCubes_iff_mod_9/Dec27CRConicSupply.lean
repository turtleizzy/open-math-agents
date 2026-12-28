import Dec27CRConicExact

/-! In a fixed window the second exponent can be frozen before an
arbitrary lower bound is prescribed on the first exponent. -/

namespace ThreeCubesResearch.CR
open ThreeCubesResearch.ID

structure Marked (M U z b w : ℤ) (d p q l : ℕ) : Prop extends Raw M U z where
  modulus : U ≡ 1 [ZMOD (d:ℤ)]
  num : z ≡ b [ZMOD (d:ℤ)]
  higher : ((p:ℤ)*q)^l*U ∣ 3*M-(z+w*U)^3

variable {M b : ℤ} {p q d : ℕ}

private theorem big {i : ℕ} {Q : ℤ} (hp : 1 < p) (hQ : 0 < Q)
    {K : ℤ} (hi : K.natAbs ≤ i) : K < (p:ℤ)^i*Q := by
  have h1 : K.natAbs < p^i := hi.trans_lt (Nat.lt_pow_self hp)
  have h2 : |K| < (p:ℤ)^i := by
    rw [←Int.natCast_natAbs]
    exact_mod_cast h1
  exact ((le_abs_self K).trans_lt h2).trans_le
    (le_mul_of_one_le_right (by positivity) (by omega))

theorem raw_supply (hp : RootBase (3*M) p) (hq : RootBase (3*M) q)
    (hn : ¬ ∃ y : ℤ, y^3=3*M) (hb : Bases p q) (hc : Nat.Coprime d (p*q))
    (hd0 : 0 < d) (h6 : (6:ℤ) ∣ d) (hb3 : 3 ∣ 1+b) (w : ℤ) (l N : ℕ) :
    ∃ j ≥ N, ∀ I : ℕ, ∃ i ≥ I, ∃ z : ℤ, Marked M ((p:ℤ)^i*q^j) z b w d p q l := by
  have hp0 := zero_lt_one.trans hb.pgt
  have hq0 := zero_lt_one.trans hb.qgt
  obtain ⟨j,hj,hh⟩ := fixed_smooth hp hq hn hb hd0 hc (b+w) l N
    (show (-2:ℝ)/3+w < -16/25+w by linarith)
  refine ⟨j,hj,?_⟩
  intro I
  obtain ⟨i,hi,hu,z,hz,hd,h1,h2⟩ := hh (I+(12*M).natAbs)
  have hu' := Int.natCast_modEq_iff.mpr hu
  push_cast at hu'
  have hU : 0 < (p:ℤ)^i*q^j := by positivity
  have hU' : 0 < (p:ℝ)^i*q^j := by positivity
  obtain ⟨r,hr⟩ := h6.trans hu'.dvd
  let U := (p:ℤ)^i*q^j
  have hz' : z-w*U ≡ b [ZMOD (d:ℤ)] := by
    simpa using hz.sub (hu'.mul_left w)
  obtain ⟨s,hs⟩ := h6.trans hz'.dvd
  obtain ⟨t,ht⟩ := hb3
  have hh' := hd.dvd
  rw [mul_assoc] at hh'
  refine ⟨i,by omega,z-w*U,⟨hU,⟨1,r,by linarith⟩,?_,?_,?_,?_,?_⟩,hu',hz',?_⟩
  · have ht : z-w*U ≡ z [ZMOD U] := Int.modEq_iff_dvd.mpr ⟨w,by ring⟩
    exact ((ht.pow 3).trans (Int.modEq_iff_dvd.mpr
      ((dvd_mul_left _ _).trans hh'))).dvd
  · exact ⟨t-2*(r+s),by linarith⟩
  · have h3 := (lt_div_iff₀ hU').mp h1
    have h4 : (p:ℝ)^i*q^j ≤ 3*((p:ℝ)^i*q^j+(z-w*((p:ℝ)^i*q^j))) := by linarith
    unfold U
    exact_mod_cast h4
  · have h3 := (div_lt_iff₀ hU').mp h2
    have h4 : 2*((p:ℝ)^i*q^j+(z-w*((p:ℝ)^i*q^j))) ≤ (p:ℝ)^i*q^j := by linarith
    unfold U
    exact_mod_cast h4
  · have hbig : 12*M < (p:ℤ)^i*q^j := big hb.pgt (by positivity) (by omega)
    exact hbig.le.trans (le_self_pow₀ (by omega) (by decide : 3≠0))
  unfold U
  rwa [sub_add_cancel]

theorem fixed_residue {Q : ℤ} (hQ : 0 < Q) (s : ℕ → ℤ) :
    ∃ a : ℤ, ∀ N : ℕ, ∃ l ≥ N, s l ≡ a [ZMOD Q] := by
  by_contra! h
  choose f hf using h
  let t := Finset.Ico (0:ℤ) Q
  let I := t.sup f
  have hm : s I % Q ∈ t :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hQ.ne',Int.emod_lt_of_pos _ hQ⟩
  apply hf (s I % Q) I (Finset.le_sup (f:=f) hm)
  exact (Int.mod_modEq _ _).symm

#print axioms raw_supply
#print axioms fixed_residue
end ThreeCubesResearch.CR
