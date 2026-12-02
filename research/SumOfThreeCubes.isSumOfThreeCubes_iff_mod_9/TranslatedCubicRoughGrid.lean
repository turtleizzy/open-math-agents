import CubicRoughGrid

/-! Distribution of the cubic sieve on a fixed affine lattice. At primes
dividing its spacing the polynomial value is a prescribed unit. At all other
primes the affine substitution permutes both residue coordinates. -/
namespace ThreeCubesResearch.TranslatedCubicRoughGrid
open Finset SquarefreeCubicDensities SquarefreeBonferroni

def hit (a b c d : ℤ) (M U V : ℕ) (z : ℕ × ℕ) (p : ℕ) :=
  actualHit a b c d (U+M*z.1,V+M*z.2) p

noncomputable def weight (a b c d : ℤ) (M p : ℕ) : ℝ :=
  if p ∣ M then 0 else density a b c d p

private def representatives (q : ℕ) [NeZero q] : (ZMod q × ZMod q) ↪ (ℕ × ℕ) where
  toFun z := (z.1.val,z.2.val)
  inj' _ _ h := Prod.ext (ZMod.val_injective q (congrArg Prod.fst h))
    (ZMod.val_injective q (congrArg Prod.snd h))

private theorem residue_count (X q : ℕ) [NeZero q] (S : Finset (ZMod q × ZMod q)) :
    let G := Ico X (2*X) ×ˢ Ico X (2*X)
    |((G.filter (fun z => ((z.1:ZMod q),(z.2:ZMod q))∈S)).card:ℝ) -
      S.card*((X:ℝ)/q)^2| ≤ S.card*(2*((X:ℝ)/q)+1) := by
  dsimp only
  let R := S.map (representatives q)
  have range (z) (hz:z∈R) : z.1<q ∧ z.2<q := by
    obtain ⟨v,_,rfl⟩ := mem_map.mp hz
    exact ⟨ZMod.val_lt _,ZMod.val_lt _⟩
  have eq : ((Ico X (2*X) ×ˢ Ico X (2*X)).filter
      (fun z => ((z.1:ZMod q),(z.2:ZMod q))∈S))=boxHits X q R := by
    ext z
    simp only [boxHits,mem_filter,and_congr_right_iff]
    intro _
    have h : representatives q ((z.1:ZMod q),(z.2:ZMod q))=(z.1%q,z.2%q) :=
      Prod.ext (ZMod.val_natCast q _) (ZMod.val_natCast q _)
    rw [←h]
    simp only [R,mem_map']
  rw [eq]
  have h := (Rat.cast_le (K:=ℝ)).mpr (distribution X q (Nat.pos_of_ne_zero (NeZero.ne _)) R range)
  push_cast at h
  simpa only [R,card_map] using h

private theorem excluded {a b c d : ℤ} {M U V p : ℕ}
    (unit : IsCoprime (M:ℤ) (value a b c d (U:ℤ) (V:ℤ)))
    (hp : p.Prime) (pd : p∣M) (z : ℕ × ℕ) : hit a b c d M U V z p=false := by
  have pm : (M:ZMod p)=0 := (ZMod.natCast_eq_zero_iff ..).mpr pd
  have u : ¬(p:ℤ)∣value a b c d (U:ℤ) (V:ℤ) := fun dv =>
    (Nat.prime_iff_prime_int.mp hp).not_isUnit (unit.isUnit_of_dvd' (by exact_mod_cast pd) dv)
  simp only [hit,actualHit,decide_eq_false_iff_not]
  intro dv
  apply u
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr dv
  simpa [value,pm] using eq

theorem moment (a b c d : ℤ) (M U V : ℕ)
    (unit : IsCoprime (M:ℤ) (value a b c d (U:ℤ) (V:ℤ)))
    (X : ℕ) (P : Finset ℕ) (prime : ∀p∈P,p.Prime) :
    let q := ∏p∈P,p
    |(∑ z ∈ (Ico X (2*X) ×ˢ Ico X (2*X)),
       ∏ p ∈ P, (if hit a b c d M U V z p then (1:ℝ) else 0)) -
       X^2*(∏ p ∈ P, weight a b c d M p)| ≤ rho a b c d q*(2*((X:ℝ)/q)+1) := by
  let q := ∏p∈P,p
  have : NeZero q := ⟨prod_ne_zero_iff.mpr (fun p hp => (prime p hp).ne_zero)⟩
  by_cases bad : ∃p∈P,p∣M
  · obtain ⟨p,hp,pd⟩ := bad
    have null (z : ℕ × ℕ) : (∏ l ∈ P, (if hit a b c d M U V z l then (1:ℝ) else 0))=0 :=
      prod_eq_zero hp (by simp [excluded unit (prime p hp) pd z])
    have zero : (∏ l ∈ P, weight a b c d M l)=0 := prod_eq_zero hp (by simp [weight,pd])
    dsimp only
    simp only [null,sum_const_zero,zero,mul_zero,sub_self,abs_zero]
    positivity
  push Not at bad
  have co : M.Coprime q := Nat.coprime_prod_right_iff.mpr fun p hp =>
    ((prime p hp).coprime_iff_not_dvd.mpr (bad p hp)).symm
  obtain ⟨m,hm⟩ := (ZMod.isUnit_iff_coprime M q).mpr co
  let e (s : ℕ) := m.mulLeft.trans (Equiv.addLeft (s:ZMod q))
  let E := (e U).prodCongr (e V)
  let S := (roots q a b c d).map E.symm.toEmbedding
  have affine (z : ℕ × ℕ) : E ((z.1:ZMod q),(z.2:ZMod q)) =
      (((U+M*z.1:ℕ):ZMod q),((V+M*z.2:ℕ):ZMod q)) := by
    change ((U:ZMod q)+(m:ZMod q)*z.1,(V:ZMod q)+(m:ZMod q)*z.2)=_
    simp [hm]
  let w (z : ℕ × ℕ) := value a b c d ((U+M*z.1:ℕ):ℤ) ((V+M*z.2:ℕ):ℤ)
  have member (z : ℕ × ℕ) : ((z.1:ZMod q),(z.2:ZMod q))∈S ↔ (q:ℤ)∣w z := by
    rw [Finset.mem_map_equiv,Equiv.symm_symm,affine,←ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [roots,mem_filter,mem_univ,true_and]
    simp [w,value]
  have ind (z : ℕ × ℕ) : (∏ p ∈ P, (if hit a b c d M U V z p then (1:ℝ) else 0))=
      if ((z.1:ZMod q),(z.2:ZMod q))∈S then 1 else 0 := by
    simp only [member]
    by_cases h : (q:ℤ)∣w z
    · rw [if_pos h]
      apply prod_eq_one
      intro p hp
      change (if decide ((p:ℤ)∣w z) then (1:ℝ) else 0)=1
      simp [(modulus_dvd P prime _).mp h p hp]
    · rw [if_neg h]
      rw [modulus_dvd P prime _] at h
      push Not at h
      obtain ⟨p,hp,miss⟩ := h
      apply prod_eq_zero hp
      change (if decide ((p:ℤ)∣w z) then (1:ℝ) else 0)=0
      simp [miss]
  have prodw : (∏p∈P,weight a b c d M p)=(rho a b c d q:ℝ)/(q:ℝ)^2 := by
    rw [Finset.prod_congr rfl (fun p hp => show weight a b c d M p=density a b c d p from if_neg (bad p hp))]
    change (∏p∈P, (rho a b c d p:ℝ)/(p:ℝ)^2)=(rho a b c d (∏p∈P,p):ℝ)/((∏p∈P,p:ℕ):ℝ)^2
    rw [rho_modulus a b c d P prime]
    push_cast
    rw [prod_div_distrib,prod_pow]
  change |(∑ z ∈ _, _) - (X:ℝ)^2*(∏p∈P,weight a b c d M p)| ≤ (rho a b c d q:ℝ)*_
  simp_rw [ind]
  rw [Finset.sum_boole,prodw,rho_pos_mod]
  have sc : S.card=(roots q a b c d).card := card_map _
  have h := residue_count X q S
  dsimp only at h
  rw [sc] at h
  convert h using 2
  ring

noncomputable def model (a b c d : ℤ) (cop : IsCoprime a d) (M U V : ℕ)
    (unit : IsCoprime (M:ℤ) (value a b c d (U:ℤ) (V:ℤ))) : RoughGrid a b c d where
  hit := hit a b c d M U V
  weight := weight a b c d M
  localBounds p hp := by
    by_cases pd : p∣M
    · simp [weight,pd]; positivity
    · simpa [weight,pd] using local_density a b c d cop p hp
  moment := moment a b c d M U V unit

#print axioms moment
end ThreeCubesResearch.TranslatedCubicRoughGrid
