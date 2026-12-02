import UniformPrimeDenominatorTheorem
import CompositeCubicValues

/-! Unconditional reduced denominators in every reduced progression.
The prime-denominator theorem additionally uses Heath-Brown and Moroz. -/
namespace ThreeCubesResearch.UniformPrimeProgressions
open CubicPath TangentPencil PrimeDenominatorForms

def ReducedConclusion (n : ℤ) (M : ℕ) (r : ℤ) (L : ℕ) : Prop :=
  ∃ (D : ℤ) (W : Point ℤ), (L:ℤ)<D ∧ (D:ZMod M)=r ∧ W 3=D ∧
    On n W ∧ ∃ i : Fin 3, IsCoprime D (W i.castSucc)

theorem reduced_of_pencil {n r : ℤ} {M : ℕ} (hm : M≠0) (hr : IsCoprime (M:ℤ) r)
    (family : HasPencil n M r) (L : ℕ) : ReducedConclusion n M r L := by
  obtain ⟨A,B,C,E,i,R,ha,hcop,_,on,cl,hR,bd⟩ := family
  have ma : IsCoprime (M:ℤ) (A 3) := (ZMod.coe_int_isUnit_iff_isCoprime ..).1
    (cl ▸ (ZMod.coe_int_isUnit_iff_isCoprime ..).2 hr)
  obtain ⟨x,y,cp,he,hl,fr⟩ := CompositeCubicValues.values (b:=B 3) (c:=C 3) ha hR hcop hm ma L
  let W := atBinary A B C E x y
  refine ⟨W 3,W,hl,((ZMod.intCast_eq_intCast_iff ..).2 he).trans cl,rfl,on x y,i,?_⟩
  apply Int.isCoprime_iff_nat_coprime.2
  apply Nat.coprime_of_dvd
  intro p hp hd hn
  have pr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
  have d := Int.natCast_dvd.2 hd
  exact pr.not_isUnit (fr.isUnit_of_dvd' d (bd x y p cp d (Int.natCast_dvd.2 hn)))

theorem reduced_all_targets {n : ℤ} (hn : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    {M : ℕ} (hm : M≠0) {r : ℤ} (hr : IsCoprime (M:ℤ) r) (L : ℕ) : ReducedConclusion n M r L := by
  by_cases nz : n=0
  · subst n
    letI : NeZero M := ⟨hm⟩
    let d : ℕ := (r:ZMod M).val+M*(L+1)
    let W : Point ℤ := ![1,-1,0,(d:ℤ)]
    have big : L<d := by
      dsimp only [d]
      have hh : L+1≤M*(L+1) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm)
      omega
    refine ⟨d,W,by exact_mod_cast big,?_,rfl,by change (1:ℤ)^3+(-1)^3+0^3=0*(d:ℤ)^3; ring,0,?_⟩
    · simp [d]
    · exact ⟨0,1,by change 0*(d:ℤ)+1*1=1; ring⟩
  obtain ⟨e,he,eq⟩ := PrimitiveCubicValues.unit_lift (N:=6*M) (Nat.mul_ne_zero (by decide) hm) (dvd_mul_left M 6) hr
  push_cast at he
  have center := centers_of_base UniformProjection.first_base_free n nz hn M hm e he
  exact reduced_of_pencil hm hr (pencil_from_local_center hm he ((ZMod.intCast_eq_intCast_iff ..).2 eq) center) L

theorem reduced_114 {M : ℕ} (hm : M≠0) {r : ℤ} (hr : IsCoprime (M:ℤ) r) (L : ℕ) :
    ReducedConclusion 114 M r L := reduced_all_targets (by decide) hm hr L

/-- The positive D is the least common denominator of the rational triple. -/
theorem rational_of_reduced {n r : ℤ} {M L : ℕ} (h : ReducedConclusion n M r L) :
    ∃ (D : ℤ) (v : Fin 3 → ℚ), (L:ℤ)<D ∧ (D:ZMod M)=r ∧
      v 0^3+v 1^3+v 2^3=(n:ℚ) ∧
      ∀ d : ℤ, (∀ i : Fin 3, ∃ z : ℤ, (d:ℚ)*v i=z) ↔ D∣d := by
  obtain ⟨D,W,hl,hc,wd,on,i,cp⟩ := h
  have nn : (D:ℚ)≠0 := by exact_mod_cast (ne_of_gt ((show 0≤(L:ℤ) by positivity).trans_lt hl))
  let v : Fin 3 → ℚ := fun j => (W j.castSucc:ℚ)/(D:ℚ)
  refine ⟨D,v,hl,hc,?_,?_⟩
  · change ((W 0:ℚ)/(D:ℚ))^3+((W 1:ℚ)/(D:ℚ))^3+((W 2:ℚ)/(D:ℚ))^3=(n:ℚ)
    have hz : W 0^3+W 1^3+W 2^3=n*D^3 := wd ▸ on
    have hq := congrArg (Int.castRingHom ℚ) hz
    field_simp
    simpa [mul_comm] using hq
  · intro d
    constructor
    · intro all
      obtain ⟨z,hz⟩ := all i
      change (d:ℚ)*((W i.castSucc:ℚ)/(D:ℚ))=z at hz
      field_simp at hz
      have eq : d*W i.castSucc=D*z := by exact_mod_cast hz
      exact cp.dvd_of_dvd_mul_right (eq ▸ dvd_mul_right _ _)
    · rintro ⟨q,rfl⟩ j
      refine ⟨q*W j.castSucc,?_⟩
      dsimp [v]
      push_cast
      field_simp

theorem reduced_rational_all_targets {n : ℤ} (hn : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    {M : ℕ} (hm : M≠0) {r : ℤ} (hr : IsCoprime (M:ℤ) r) (L : ℕ) :
    ∃ (D : ℤ) (v : Fin 3 → ℚ), (L:ℤ)<D ∧ (D:ZMod M)=r ∧
      v 0^3+v 1^3+v 2^3=(n:ℚ) ∧
      ∀ d : ℤ, (∀ i : Fin 3, ∃ z : ℤ, (d:ℚ)*v i=z) ↔ D∣d :=
  rational_of_reduced (reduced_all_targets hn hm hr L)

theorem reduced_progressions_iff (n : ℤ) :
    (∀ M : ℕ, M≠0 → ∀ r : ℤ, IsCoprime (M:ℤ) r → ∀ L, ReducedConclusion n M r L) ↔
      ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) := by
  constructor
  · intro h
    obtain ⟨D,W,_,cl,wd,on,_⟩ := h 9 (by decide) 1 ⟨0,1,by norm_num⟩ 0
    have eq : W 0^3+W 1^3+W 2^3=n*D^3 := wd ▸ on
    have q : (W 0:ZMod 9)^3+(W 1:ZMod 9)^3+(W 2:ZMod 9)^3=(n:ZMod 9) := by
      have d1 : (D:ZMod 9)=1 := by simpa using cl
      simpa [d1] using congrArg (Int.castRingHom (ZMod 9)) eq
    have ns : ∀ x y z : ZMod 9, x^3+y^3+z^3≠4 ∧ x^3+y^3+z^3≠5 := by decide +kernel
    have ne := ns (W 0) (W 1) (W 2)
    rw [q] at ne
    rintro (h|h)
    · exact ne.1 (by simpa using (ZMod.intCast_eq_intCast_iff ..).2 h)
    · exact ne.2 (by simpa using (ZMod.intCast_eq_intCast_iff ..).2 h)
  · exact fun ad _ hm _ hr L => reduced_all_targets ad hm hr L

#print axioms reduced_rational_all_targets
#print axioms reduced_progressions_iff
#print axioms reduced_all_targets
#print axioms reduced_114
#print axioms rational_of_reduced
end ThreeCubesResearch.UniformPrimeProgressions
