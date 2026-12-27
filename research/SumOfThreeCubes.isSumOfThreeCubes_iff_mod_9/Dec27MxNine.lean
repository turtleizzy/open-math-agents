import Dec27MxUniversal

/-! The sharp obstruction for the remaining trace occurs already modulo nine. -/
namespace ThreeCubesResearch.GUCone.Approx
open Dec26GCMatrix Matrix

variable {n a G t : ℤ}

theorem norm_three (h : 9∣a^2+a*G+G^2) : 3∣a ∧ 3∣G := by
  have hd : (3:ℤ)∣(a-G)^2 := by
    rw [show (a-G)^2=a^2+a*G+G^2-3*(a*G) by ring]
    omega
  have he := Int.prime_three.dvd_of_dvd_pow hd
  obtain ⟨w,hw⟩ := he
  have ha : a=G+3*w := by omega
  have hg : (3:ℤ)∣G^2 := by
    rw [ha,show (G+3*w)^2+(G+3*w)*G+G^2=3*G^2+9*(G*w+w^2) by ring] at h
    omega
  have := Int.prime_three.dvd_of_dvd_pow hg
  omega

set_option maxHeartbeats 800000 in
private theorem residue (H A z a b t : ℤ) :
    (9:ℤ)∣(mat H (3*A) z (3*a) b (9*t)).det-((-H-b)^3+b^3+z^3) := by
  simp [mat,det_fin_three]
  ring_nf
  omega

theorem necessary {U : Mat} (h : test n t U) (ht : 9∣t) :
    ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  obtain ⟨H,G,z,a,b,e,he,_⟩ := point_of_matrix h
  obtain ⟨⟨a',ea⟩,⟨g,eg⟩⟩ := norm_three
    (show 9∣a^2+a*G+G^2 by rw [←he];exact dvd_mul_of_dvd_right ht _)
  obtain ⟨u,eu⟩ := ht
  have hn := h.1
  rw [e,ea,eg,eu] at hn
  have hz := residue H g z a' b u
  rw [hn] at hz
  have ht9 : (n:ZMod 9)=((-H-b:ℤ):ZMod 9)^3+b^3+z^3 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr hz
    push_cast at h0 ⊢
    exact sub_eq_zero.mp h0
  have tab : ∀ x y z : ZMod 9, x^3+y^3+z^3≠4 ∧ x^3+y^3+z^3≠5 := by decide
  rw [show (9:ℤ)=(9:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 9,
    ←ZMod.intCast_eq_intCast_iff _ _ 9]
  push_cast
  rw [ht9]
  exact not_or.mpr (tab _ _ _)

theorem sharp : test 4 (-3) (mat (-1) (-2) (-1) 1 1 (-3)) := by
  have h := traces (-1) (-2) (-1) 1 1 (-3)
  have hd : (mat (-1) (-2) (-1) 1 1 (-3)).det=4 := by
    rw [det_fin_three]
    decide
  exact ⟨hd,h.1,by simpa using h.2.1,h.2.2⟩

theorem iff_all (hn : n≠0) :
    AllModuli n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  refine ⟨fun h => ?_,all_moduli hn⟩
  obtain ⟨t,U,e,d,_⟩ := h 3 (by decide) 0
  exact necessary e (by norm_num at d;exact d)

#print axioms iff_all
#print axioms sharp
end ThreeCubesResearch.GUCone.Approx
