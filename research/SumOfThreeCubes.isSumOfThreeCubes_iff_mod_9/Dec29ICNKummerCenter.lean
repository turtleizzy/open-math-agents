import UniformPrimeDenominatorTheorem

/-! A fixed rational center with integral points on its tangent section at every prime. -/

namespace ThreeCubesResearch.ICN.Kummer
open CubicPath TangentPencil TangentLifts UniformPrimeProgressions

def GoodDir (n : ℤ) (C : Point ℤ) (p : ℕ) : Prop :=
  ∃ (U A : Point ℤ) (s : ℤ), s ≠ 0 ∧ mix n C U = 0 ∧
    third n C U = scale s A ∧ ¬ (p:ℤ) ∣ A 3

private theorem pick {n : ℤ} {C : Point ℤ} (prim : PrimitiveNumerators C)
    {m g : ℕ} (hm : m ≠ 0) (adm : Admits n C g 1 m) :
    ∃ U : Point ℤ, mix n C U = 0 ∧ U 3 = 0 ∧ (m:ℤ) ∣ third n C U 3 - g := by
  obtain ⟨V,ht,hw,hd⟩ := adm
  let J : Point (ZMod 1) := fun _ => 0
  obtain ⟨U,hu,h3,red,_⟩ := TangentDirectionCRT.two hm (by decide : 1≠0) (Nat.coprime_one_right _)
    n C prim V J ht (Subsingleton.elim _ _) hw rfl
  refine ⟨U,hu,h3,(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ?_⟩
  rw [Int.cast_sub,Int.cast_natCast,sub_eq_zero]
  have eq := congrFun (reduce_third m n C U) 3
  rw [red] at eq
  exact eq.trans (by simpa using hd)

private theorem atThree {n : ℤ} {C : Point ℤ} (prim : PrimitiveNumerators C)
    {g : ℕ} (hg : g = 1 ∨ g = 3) (cop : IsCoprime (6:ℤ) (C 3))
    (adm : Admits n C g 1 (g*9)) : GoodDir n C 3 := by
  have h0 : (g:ℤ) ≠ 0 := by omega
  have hg3 : (g:ℤ) ∣ 3 := by rcases hg with rfl|rfl <;> decide
  have hg6 : (g:ℤ) ∣ 6 := hg3.trans (by decide)
  obtain ⟨U,ht,hu,k,hk⟩ := pick prim (by omega) adm
  have eq : third n C U 3 = (g:ℤ)*(1+9*k) := by
    push_cast at hk
    linear_combination hk
  have hf : surface n U * C 3 = (g:ℤ)*(1+9*k) := by simpa [third,hu] using eq
  have dv : (g:ℤ) ∣ surface n U :=
    (cop.of_isCoprime_of_dvd_left hg6).dvd_of_dvd_mul_right ⟨_,hf⟩
  have all (i : Fin 4) : (g:ℤ) ∣ third n C U i :=
    dvd_sub (dvd_mul_of_dvd_left dv _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hg3 _) _)
  choose A hA using all
  refine ⟨U,A,g,h0,ht,funext hA,?_⟩
  have ha : A 3 = 1+9*k := mul_left_cancel₀ h0 ((hA 3).symm.trans eq)
  rw [ha]
  omega

theorem adelic_center {n : ℤ} (hn : n ≠ 0)
    (ha : ¬ (n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) :
    ∃ C : Point ℤ, On n C ∧ 1 < (C 3).natAbs ∧
      C 0 ^ 2 ≠ C 1 ^ 2 ∧ C 0 ^ 2 ≠ C 2 ^ 2 ∧ C 1 ^ 2 ≠ C 2 ^ 2 ∧
      ∀ p : ℕ, p.Prime → GoodDir n C p := by
  obtain ⟨C,g,on,hd,hc,_,h01,h02,h12,prim,cop,hg,adm⟩ :=
    centers_of_base UniformProjection.first_base_free n hn ha 1 (by decide) 1 ⟨0,1,by ring⟩
  refine ⟨C,on,hd,h01,h02,h12,?_⟩
  intro p hp
  by_cases h2 : p = 2
  · subst p
    obtain ⟨U,ht,_,k,hk⟩ := pick prim (m:=2) (g:=g) (by decide)
      (by simpa using adm 2 (by decide) (by decide))
    refine ⟨U,third n C U,1,one_ne_zero,ht,by funext i; simp [scale],?_⟩
    omega
  by_cases h3 : p = 3
  · subst p
    exact atThree prim hg hc.of_mul_left_left (by simpa using adm 3 (by decide) (by decide))
  have hp5 : 5 ≤ p := by
    by_contra! lt
    interval_cases p <;> contradiction
  obtain ⟨S,_,hs⟩ := normal_section n C prim
  obtain ⟨U,ht,hu⟩ := away n C S p hp.ne_zero (by simpa [hp.primeFactors] using hp5) hs on cop
  refine ⟨U,third n C U,1,one_ne_zero,ht,by funext i; simp [scale],fun d => ?_⟩
  have pr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
  exact pr.not_isUnit (hu.isUnit_of_dvd' (dvd_refl _) d)

#print axioms adelic_center
end ThreeCubesResearch.ICN.Kummer
