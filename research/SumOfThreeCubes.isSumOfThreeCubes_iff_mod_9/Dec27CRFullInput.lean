import Dec27CRFullResidual

/-! Local choices for the rational seed. -/

namespace ThreeCubesResearch.CRSplit.Full
open Whole

structure Plan (b : ℤ) (d : ℕ) : Prop where
  nz : b≠0
  pos : 0<d
  good : Eligible b d
  avoid : d.Coprime (42*b.natAbs)

def seven (b : ZMod 7) : ZMod 7 :=
  if b=0 then 4 else if b=3 then -1 else if b=4 then 1 else 0

def bound (b : ℤ) (d : ℕ) := max (max 7 b.natAbs) d

structure Input (b : ℤ) (d : ℕ) (h : ℤ) : Prop where
  plan : Plan b d
  pos : 0<h
  two : h ≡ b+1 [ZMOD 2]
  three : h ≡ b+1 [ZMOD 3]
  nine : 9∣b → h ≡ 4*(1+b/3) [ZMOD 9]
  at7 : (h:ZMod 7) = seven b
  atB : ∀ p : ℕ, p.Prime → 3<p → (p:ℤ)∣b → h ≡ 4 [ZMOD p]
  atD : (d:ℤ)∣h

variable {b h : ℤ} {d p : ℕ}

theorem Plan.avoid_small (f : Plan b d) (hp : p.Prime) (pd : p∣d) :
    3<p ∧ p≠7 ∧ ¬(p:ℤ)∣b := by
  have hn := hp.coprime_iff_not_dvd.mp (f.avoid.of_dvd_left pd)
  have h7 : p≠7 := by
    rintro rfl
    exact hn (dvd_mul_of_dvd_left (by decide) _)
  exact ⟨split_gt hp (f.good p hp pd).1,h7,(f.good p hp pd).2.1⟩

theorem bound_b (f : Plan b d) (pd : (p:ℤ)∣b) : p≤bound b d := by
  have h := f.nz
  have dv : p∣b.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr pd
  exact ((Nat.le_of_dvd (by omega) dv).trans (le_max_right _ _)).trans (le_max_left _ _)

theorem bound_d (f : Plan b d) (pd : p∣d) : p≤bound b d :=
  (Nat.le_of_dvd f.pos pd).trans (le_max_right _ _)

theorem Plan.input (f : Plan b d) : ∃ h, Input b d h := by
  let a (p : ℕ) : ℤ :=
    if p=2 then b+1 else if p=3 then (if 9∣b then 4*(1+b/3) else b+1)
    else if p=7 then (seven b).val else if p∣d then 0 else 4
  let Q (p : ℕ) (x : ℤ) := x ≡ a p [ZMOD (p:ℤ)^(d.factorization p+2)]
  obtain ⟨x,P,hx,hp,hall⟩ := patch (bound b d) Q
    (fun p _ _ => ⟨a p,d.factorization p+2,fun _ h => h⟩)
  let h := x+P*1
  have h1 (p : ℕ) (pr : p.Prime) (hl : p≤bound b d) : h ≡ a p [ZMOD p] :=
    (hall 1 p pr hl).of_dvd (dvd_pow_self _ (by omega))
  have h9 : h ≡ a 3 [ZMOD 9] := by
    have e := hall 1 3 Nat.prime_three (by unfold bound;omega)
    exact e.of_dvd (by
      change ((3:ℕ):ℤ)^2 ∣ ((3:ℕ):ℤ)^(d.factorization 3+2)
      exact pow_dvd_pow _ (by omega))
  have h7 : (h:ZMod 7)=seven b := by
    have he := (ZMod.intCast_eq_intCast_iff _ _ 7).mpr
      (h1 7 (by decide) (by unfold bound;omega))
    simpa [a] using he
  refine ⟨h,f,by unfold h;omega,?_,?_,?_,h7,?_,?_⟩
  · simpa [a] using h1 2 Nat.prime_two (by unfold bound;omega)
  · have e := h1 3 Nat.prime_three (by unfold bound;omega)
    by_cases dv : 9∣b
    · have e' : h ≡ 4*(1+b/3) [ZMOD 3] := by simpa [a,dv] using e
      unfold Int.ModEq at e' ⊢
      omega
    · simpa [a,dv] using e
  · intro dv
    simpa [a,dv] using h9
  · intro p pp gt pb
    have nd : ¬p∣d := fun pd => (f.avoid_small pp pd).2.2 pb
    by_cases p7 : p=7
    · subst p
      have nb := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr pb
      rw [←ZMod.intCast_eq_intCast_iff]
      simp [h7,seven,nb]
    simpa [a,show p≠2 by omega,show p≠3 by omega,p7,nd] using h1 p pp (bound_b f pb)
  · have eh : 0 ≡ h [ZMOD d] := by
      apply assemble f.pos
      intro p pp pd
      obtain ⟨gt,p7,_⟩ := f.avoid_small pp pd
      have e : h ≡ a p [ZMOD (p:ℤ)^(d.factorization p+1)] :=
        (hall 1 p pp (bound_d f pd)).of_dvd (pow_dvd_pow _ (by omega))
      simpa [a,show p≠2 by omega,show p≠3 by omega,p7,pd] using e.symm
    simpa using eh.dvd

#print axioms Plan.input

end ThreeCubesResearch.CRSplit.Full
