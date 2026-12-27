import Dec27IDWindow

/-! Prescribe the residue of a root of the cubic and both an upper and
a lower bound on its size relative to a large prime factor. -/

namespace ThreeCubesResearch.ID
variable {n : ℕ} {D : ℤ}

private theorem preset (hn : 0<n) (hD : 0<D) (b : ℤ) (M : ℕ) :
    ∃ r : ℕ, r.Prime ∧ M < r ∧ ∃ S : ℤ, 0 < S ∧ S < r ∧
      S ≡ b [ZMOD D] ∧ S^3 ≡ (n:ℤ) [ZMOD (r:ℤ)] := by
  let B := b%D+((n:ℤ)+1)*D
  have hb : (n:ℤ)<B := by
    have h1 := Int.emod_nonneg b hD.ne'
    have := mul_le_mul_of_nonneg_left (show 1≤D by omega)
      (show 0≤(n:ℤ)+1 by omega)
    unfold B
    omega
  have hb' : B ≡ b [ZMOD D] := by
    have ht : B ≡ b%D [ZMOD D] := Int.modEq_iff_dvd.mpr
      ⟨-((n:ℤ)+1),by unfold B;ring⟩
    exact ht.trans (Int.mod_modEq _ _)
  obtain ⟨S,r,hM,hS,hr,hp,he,hd⟩ := small_cube_root_mod hn
    (show n<B.toNat by omega) 1 M D.toNat (by omega)
  refine ⟨r,hp,by omega,S,by omega,by omega,?_,(Int.modEq_iff_dvd.mpr hd).symm⟩
  have he' := Int.natCast_modEq_iff.mpr he
  rw [Int.toNat_of_nonneg (by omega : 0≤B),Int.toNat_of_nonneg hD.le] at he'
  exact he'.trans hb'

private theorem scale_bounds {r t L x H : ℤ} {k : ℕ} (hk : 0<k) (hL : 2≤L)
    (ht : t≠0) (h1 : 0<x) (h2 : x<r) (h3 : (k:ℤ)*(L+1)*|t| < H) :
    r < |x+L*r*t| ∧ (k:ℤ)*|x+L*r*t| < H*r := by
  have htl : 1 ≤ |t| := by have := abs_pos.mpr ht;omega
  have hr : 0<r := by omega
  have hkp : 0<(k:ℤ) := by exact_mod_cast hk
  have hprod : |L*r*t|=L*r*|t| := by
    rw [abs_mul,abs_of_pos (mul_pos (by omega) hr)]
  constructor
  · have h4 := mul_le_mul_of_nonneg_left htl (show 0≤L*r by have : 0<L := by omega
                                                            positivity)
    have h5 := mul_le_mul_of_nonneg_right hL hr.le
    have h6 := abs_add_le (x+L*r*t) (-x)
    rw [add_right_comm,add_neg_cancel,zero_add,hprod,abs_neg,abs_of_pos h1] at h6
    omega
  have h6 := abs_add_le x (L*r*t)
  rw [abs_of_pos h1,hprod] at h6
  have h7 := mul_le_mul_of_nonneg_right htl hr.le
  have h8 := mul_le_mul_of_nonneg_left
    (h6.trans (add_le_add_left (h2.le.trans (by simpa using h7)) _)) hkp.le
  calc
    _ ≤ _ := h8
    _ = (k:ℤ)*(L+1)*|t| * r := by ring
    _ < _ := mul_lt_mul_of_pos_right h3 hr

theorem scaled_roots (hn : 0<n) {L : ℤ} (hL : 2≤L) {k : ℕ} (hk : 0<k) :
    ∃ H : ℤ, 0<H ∧ H ≡ 1 [ZMOD L] ∧ ∀ (a : ℤ) (M : ℕ),
      ∃ r : ℕ, M<r ∧ r.Prime ∧ ∃ S : ℤ, (r:ℤ) < |S| ∧ (k:ℤ)*|S| < H*r ∧
      S ≡ a [ZMOD L] ∧ H*(r:ℤ) ∣ S^3 - n := by
  let j := k*(L+1).toNat
  have hj : 0<j := Nat.mul_pos hk (by omega)
  obtain ⟨H,b,J,h⟩ := root_shifts (show (0:ℤ)<n by exact_mod_cast hn)
    (show 0<L by omega) j
  have hH := h.pos
  have he := h.unit
  refine ⟨H,hH,he,?_⟩
  intro a M
  let B := b+(a-b)*H
  have hB : B ≡ b [ZMOD H] := Int.modEq_iff_dvd.mpr ⟨b-a,by unfold B;ring⟩
  have hB' : B ≡ a [ZMOD L] := by
    have := (Int.ModEq.refl b).add (he.mul_left (a-b))
    simpa [B] using this
  obtain ⟨r,hp,hM,x,hx,hx',hm,hd⟩ := preset hn
    (mul_pos hH (by omega : 0<L)) B (M+H.toNat)
  have hR : IsCoprime (r:ℤ) H := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hp.coprime_iff_not_dvd]
    intro hh
    have := Nat.le_of_dvd (show 0<H.natAbs by omega) hh
    omega
  obtain ⟨t,ht,hb,ht'⟩ := h.small_translation hj ((coprime_of_one he).symm.mul_left hR)
  let S := x+L*r*t
  have hs : (r:ℤ) < |S| ∧ (k:ℤ)*|S| < H*r := by
    unfold j at hb
    rw [Nat.cast_mul,Int.toNat_of_nonneg (by omega : 0≤L+1)] at hb
    exact scale_bounds hk hL ht hx hx' hb
  obtain ⟨hm1,hm2⟩ := (Int.modEq_and_modEq_iff_modEq_mul
    (Int.isCoprime_iff_nat_coprime.mp (coprime_of_one he))).mpr hm
  have hsm : S ≡ x [ZMOD L] := Int.modEq_iff_dvd.mpr ⟨-(r:ℤ)*t,by unfold S;ring⟩
  have hsr : S ≡ x [ZMOD (r:ℤ)] := Int.modEq_iff_dvd.mpr ⟨-L*t,by unfold S;ring⟩
  have hH' : S^3 ≡ n [ZMOD H] :=
    (((hm1.trans hB).add (Int.ModEq.refl (L*r*t))).pow 3).trans ht'
  refine ⟨r,by omega,hp,S,hs.1,hs.2,hsm.trans (hm2.trans hB'),?_⟩
  exact Int.modEq_iff_dvd.mp ((Int.modEq_and_modEq_iff_modEq_mul
    (Int.isCoprime_iff_nat_coprime.mp hR.symm)).mp
    ⟨hH',(hsr.pow 3).trans hd⟩).symm

#print axioms scaled_roots
end ThreeCubesResearch.ID
