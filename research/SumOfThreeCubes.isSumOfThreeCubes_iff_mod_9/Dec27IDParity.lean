import Dec27IDAxis
import Dec27IDSeed

/-! Simultaneous choice of the parity, three-adic and auxiliary residues. -/
namespace ThreeCubesResearch.ID.Sextic.Scale
open GUCone.Approx

variable {m a v r e n t w k : ℤ}

def Parity (n e : ℤ) : Prop :=
  (e = 1 ∧ 2 ∣ n) ∨ (e = 2 ∧ n ≡ 3 [ZMOD 4])

theorem adjust (n : ℤ) (hm : 0 < m) (hc : IsCoprime m 6) :
    ∃ b e : ℤ, 0 < b ∧ b ≤ 55*m ∧ b ≡ 1 [ZMOD 27] ∧
      IsCoprime (6*m) b ∧ Parity (n*b^3) e := by
  by_cases h : 2 ∣ n
  · exact ⟨1,1,by decide,by omega,Int.ModEq.refl _,⟨0,1,by ring⟩,
      Or.inl ⟨rfl,dvd_mul_of_dvd_left h _⟩⟩
  by_cases h3 : n ≡ 3 [ZMOD 4]
  · exact ⟨1,2,by decide,by omega,Int.ModEq.refl _,⟨0,1,by ring⟩,
      Or.inr ⟨rfl,by simpa only [one_pow,mul_one] using h3⟩⟩
  have hn : n ≡ 1 [ZMOD 4] := by unfold Int.ModEq at *; omega
  have hm2 : ¬ 2 ∣ m := by
    intro h2
    obtain ⟨u,hu⟩ := h2
    obtain ⟨x,y,hy⟩ := hc
    rw [hu] at hy
    have hw : 2*(x*u+3*y) = 1 := by linear_combination hy
    omega
  have hb : 1+54*m ≡ 3 [ZMOD 4] := by unfold Int.ModEq; omega
  refine ⟨1+54*m,2,by omega,by omega,by unfold Int.ModEq; omega,⟨-9,1,by ring⟩,?_⟩
  exact Or.inr ⟨rfl,(hn.mul (hb.pow 3)).trans (by decide)⟩

theorem choose_parameter (n v e : ℤ) (he : e=1 ∨ e=2)
    (hm : 0 < m) (hc : IsCoprime m 6) :
    ∃ t, 0 < t ∧ t < 108*m ∧ t ≡ e [ZMOD 4] ∧ t ≡ v [ZMOD 27] ∧ Good m n t := by
  obtain ⟨s,hs⟩ := away n hm.ne' hc
  have h4 : IsCoprime (4:ℤ) 27 := ⟨7,-1,by ring⟩
  obtain ⟨x,hx,hv⟩ := crt h4 e v
  have h108 : IsCoprime (4*27) m :=
    (hc.symm.pow_left (m:=3)).of_isCoprime_of_dvd_left (by decide)
  obtain ⟨y,hy,hu⟩ := crt h108 x s
  let t := y % (4*27*m)
  have ht : t ≡ y [ZMOD 4*27*m] := Int.mod_modEq _ _
  have ht' := (ht.of_dvd (dvd_mul_right (4*27) m)).trans hy
  have he' := (ht'.of_dvd (dvd_mul_right 4 27)).trans hx
  have hv' := (ht'.of_dvd (dvd_mul_left 27 4)).trans hv
  have hgood := hs.change ((ht.of_dvd (dvd_mul_left m (4*27))).trans hu)
  have hn : 0 ≤ t := Int.emod_nonneg _ (by positivity)
  have hl : t < 4*27*m := Int.emod_lt_of_pos _ (by positivity)
  unfold Int.ModEq at he'
  exact ⟨t,by omega,by omega,he',hv',hgood⟩

private theorem even_branch (N : ℤ) (hn : 2 ∣ N) (ht : t ≡ 1 [ZMOD 4])
    (h3 : 3 ∣ N + 2 - (t+1)^3) :
    ∃ k, M 1 t k = N ∧ IsCoprime 2 (F 1 t k) := by
  obtain ⟨k,hk⟩ := h3
  have h2 := (ht.add_right 1).pow 3
  have ht' : t ≡ 1 [ZMOD 2] := ht.of_dvd (by decide)
  have hk' : k ≡ 0 [ZMOD 2] := by unfold Int.ModEq at *; omega
  have hf : F 1 t k ≡ F 1 1 0 [ZMOD 2] := by simp only [F,E,R,H]; gcongr
  refine ⟨k,by unfold M; linear_combination -hk,?_⟩
  exact coprime_two (fun h => (show ¬ 2 ∣ F (1:ℤ) 1 0 by decide) (hf.dvd_iff.mp h))

private theorem odd_branch (N : ℤ) (hn : N ≡ 3 [ZMOD 4]) (ht : t ≡ 2 [ZMOD 4])
    (h3 : 3 ∣ N + 2 - (t+1)^3) :
    ∃ w k, 2*w = t ∧ M 2 w k = N ∧ IsCoprime 2 (F 2 w k) := by
  have h2 := (ht.add_right 1).pow 3
  have hw : 2 ∣ t := by unfold Int.ModEq at *; omega
  obtain ⟨w,rfl⟩ := hw
  have h6 : 6 ∣ N+2-(2*w+1)^3 := by unfold Int.ModEq at *; omega
  obtain ⟨k,hk⟩ := h6
  have hw' : w ≡ 1 [ZMOD 2] := by unfold Int.ModEq at *; omega
  have hk' : k ≡ 1 [ZMOD 2] := by unfold Int.ModEq at *; omega
  have hf : F 2 w k ≡ F 2 1 1 [ZMOD 2] := by simp only [F,E,R,H]; gcongr
  refine ⟨w,k,rfl,by unfold M; linear_combination -hk,?_⟩
  exact coprime_two (fun h => (show ¬ 2 ∣ F (2:ℤ) 1 1 by decide) (hf.dvd_iff.mp h))

theorem build (hs : Seed a v r) (hn : n ≡ a [ZMOD 27]) (hp : Parity n e)
    (ht : t ≡ e [ZMOD 4]) (hv : t ≡ v [ZMOD 27]) :
    ∃ w k, e*w = t ∧ M e w k = n ∧ IsCoprime 2 (F e w k) := by
  have h3 : 3 ∣ n+2-(t+1)^3 :=
    (((hn.add_right 2).sub ((hv.add_right 1).pow 3)).of_dvd
      (by decide : (3:ℤ) ∣ 27)).dvd_iff.mpr hs.2.2.1
  rcases hp with ⟨rfl,hn'⟩|⟨rfl,hn'⟩
  · obtain ⟨j,hj⟩ := even_branch _ hn' ht h3
    exact ⟨t,j,one_mul t,hj⟩
  · exact odd_branch _ hn' ht h3

#print axioms adjust
#print axioms choose_parameter
#print axioms build

end ThreeCubesResearch.ID.Sextic.Scale
