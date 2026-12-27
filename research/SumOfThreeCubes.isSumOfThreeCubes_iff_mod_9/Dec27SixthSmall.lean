import Dec27SixthSupply

/-! The dyadic and triadic conditions on the primitive planes. -/
namespace ThreeCubesResearch.SixthPlane
open ResidualPadic ReciprocalPlane.Turn PairSumFibers

variable {n m : ℤ}

theorem dyadic (hn : ¬4∣n) (m : ℤ) : Has ℤ_[2] n (U n m) (V n m) := by
  obtain ⟨hu,hv⟩ := residue_direction n m (p:=2) (Or.inl (by decide))
  have hU : IsUnit (U n m:ℤ_[2]) := unit_of_res (by rw [map_intCast,hu];exact one_ne_zero)
  by_cases h : (2:ℤ)∣n
  · obtain ⟨k,hk⟩ := h
    have hk1 : (k:ZMod 2)=1 := by
      have h1 : k≡1 [ZMOD 2] := by unfold Int.ModEq;omega
      simpa using (ZMod.intCast_eq_intCast_iff k 1 2).mpr h1
    obtain ⟨b,hb⟩ := simple (p:=2) (V n m^6-U n m^6) (-k) 1
      (by push_cast;rw [hu,hv,hk1];decide)
      (by push_cast;rw [hu,hv];decide)
    refine of_diagonal hU (B:=b) (x:=0) ?_
    rw [hk] at hb ⊢
    push_cast at hb ⊢
    linear_combination 2*hb
  · have he : (n:ZMod 2)≠0 := fun q => h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp q)
    have all : ∀ a : ZMod 2, a^3=a := by decide
    exact of_cube (by decide) he ⟨_,all n⟩ (not_both _ _)

private theorem three_cube (h : (n:ZMod 9)=1 ∨ (n:ZMod 9)= -1) :
    ∃ u : ℤ_[3], u^3=n := by
  rcases h with h|h
  · have eq : n≡1 [ZMOD 9] := (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using h)
    obtain ⟨k,hk⟩ := eq.symm.dvd
    exact three_lift n (1+3*k) (by omega) ⟨k^2*(1+k),by linear_combination -hk⟩
  · have eq : n≡-1 [ZMOD 9] := (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using h)
    obtain ⟨k,hk⟩ := eq.symm.dvd
    exact three_lift n (-1+3*k) (by omega) ⟨k^2*(-1+k),by linear_combination -hk⟩

private theorem cases9 : ∀ z : ZMod 9, z≠0 → z≠4 → z≠5 →
    (∃ b : ZMod 9, z-(-2)*b^3=1 ∨ z-(-2)*b^3= -1) ∨
    (-2)^2*z=1 ∨ (-2)^2*z= -1 := by decide

theorem triadic (h0 : (n:ZMod 9)≠0) (h4 : (n:ZMod 9)≠4) (h5 : (n:ZMod 9)≠5)
    (m : ℤ) : Has ℤ_[3] n (U n m) (V n m) := by
  obtain ⟨hu,hv⟩ := residue_direction n m (p:=3) (Or.inl (by decide))
  obtain ⟨hu9,hv9⟩ := residue_direction n m (p:=9) (Or.inl (by decide))
  have hU : IsUnit (U n m:ℤ_[3]) := unit_of_res (by rw [map_intCast,hu];exact one_ne_zero)
  let d := 2*(V n m^6-U n m^6)
  have hd : (d:ZMod 9)= -2 := by unfold d;push_cast;rw [hu9,hv9];ring
  have hd3 : IsUnit (d:ℤ_[3]) := by
    refine unit_of_res ?_
    rw [map_intCast]
    unfold d
    push_cast
    rw [hu,hv]
    decide
  rcases cases9 _ h0 h4 h5 with ⟨b,hb⟩ | hb
  · let B : ℤ := b.val
    have B0 : (B:ZMod 9)=b := by simp [B]
    obtain ⟨x,hx⟩ := three_cube (n:=n-d*B^3) (by
      rw [Int.cast_sub,Int.cast_mul,Int.cast_pow,hd,B0];exact hb)
    refine of_diagonal hU (x:=x) (B:=B) ?_
    change x^3+(d:ℤ_[3])*B^3=n
    rw [hx,Int.cast_sub,Int.cast_mul,Int.cast_pow,sub_add_cancel]
  · obtain ⟨x,hx⟩ := three_cube (n:=d^2*n) (by rw [Int.cast_mul,Int.cast_pow,hd];exact hb)
    obtain ⟨b,hb⟩ := hd3.dvd (a:=x)
    refine of_diagonal hU (x:=0) (B:=b) ?_
    change 0^3+(d:ℤ_[3])*b^3=n
    rw [hb,Int.cast_mul (d^2) n,Int.cast_pow] at hx
    apply mul_left_cancel₀ (pow_ne_zero 2 hd3.ne_zero)
    linear_combination hx

end ThreeCubesResearch.SixthPlane
