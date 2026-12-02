import CubeFreeResidual
import FormalConjectures.Wikipedia.SumOfThreeCubes
import Mathlib.Tactic

/-! Finite congruence certificates for families with integral polynomial
coordinates. The two target types account for the ramified prime three. -/
namespace ThreeCubesResearch.PolynomialSectionCover
open SumOfThreeCubes Polynomial

def Good (m : ℤ) : Prop := ¬(m ≡ 4 [ZMOD 9] ∨ m ≡ 5 [ZMOD 9])

instance (m : ℤ) : Decidable (Good m) := inferInstanceAs (Decidable (¬(_ ∨ _)))

private theorem scale_rep {n : ℤ} (h : IsSumOfThreeCubes n) (u : ℤ) :
    IsSumOfThreeCubes (n*u^3) := by
  obtain ⟨x,y,z,e⟩ := h
  exact ⟨x*u,y*u,z*u,by rw [e]; ring⟩

private theorem core_cases (m u : ℤ) (good : Good (m*u^3)) : Good m ∨ (3:ℤ)∣u := by
  have table : ∀ v w : ZMod 9, (v*w^3≠4 ∧ v*w^3≠5) →
      (v≠4 ∧ v≠5) ∨ w=0 ∨ w=3 ∨ w=6 := by decide
  have cast (a b : ℤ) : (a:ZMod 9)=(b:ZMod 9) ↔ a≡b [ZMOD 9] :=
    ZMod.intCast_eq_intCast_iff a b 9
  have inp : (m:ZMod 9)*(u:ZMod 9)^3≠4 ∧ (m:ZMod 9)*(u:ZMod 9)^3≠5 := by
    constructor
    · intro h; apply good; left; apply (cast _ _).mp; simpa using h
    · intro h; apply good; right; apply (cast _ _).mp; simpa using h
  rcases table _ _ inp with ok|h|h|h
  · left
    rintro (h|h)
    · exact ok.1 (by simpa using (cast _ _).mpr h)
    · exact ok.2 (by simpa using (cast _ _).mpr h)
  all_goals
    right
    first
    | have hu : u≡0 [ZMOD 9] := (cast _ _).mp (by simpa using h)
    | have hu : u≡3 [ZMOD 9] := (cast _ _).mp (by simpa using h)
    | have hu : u≡6 [ZMOD 9] := (cast _ _).mp (by simpa using h)
    change _ % 9=_ % 9 at hu
    omega

/-- It suffices to represent each positive cubefree core at its least
admissible cube multiple. -/
theorem sufficient (cover : ∀ m : ℕ, 0 < m → CubeFreeResidual.CubeFree m →
    (if Good (m:ℤ) then IsSumOfThreeCubes (m:ℤ) else IsSumOfThreeCubes (27*(m:ℤ)))) :
    ∀ n : ℤ, Good n → IsSumOfThreeCubes n := by
  intro n good
  by_cases zero : n=0
  · exact ⟨0,0,0,by simp [zero]⟩
  obtain ⟨m,u,hm,_,free,eq⟩ := CubeFreeResidual.residual (z:=0) (n:=n) (by simpa using zero)
  simp only [zero_pow (by decide : 3≠0),zero_add] at eq
  rw [←eq] at good ⊢
  have c := cover m hm free
  by_cases gm : Good (m:ℤ)
  · exact scale_rep (by simpa [gm] using c) u
  · obtain ⟨v,hv⟩ := (core_cases m u good).resolve_left gm
    have old : IsSumOfThreeCubes (27*(m:ℤ)) := by simpa [gm] using c
    convert scale_rep old v using 1 <;> rw [hv] <;> ring

/-- A finite collection of polynomial identities, one for each relevant residue
class, proves the full converse. A residue containing a forced prime cube may
be omitted. -/
theorem finite_rows (M : ℕ) (hM : 0 < M) (nine : 9 ∣ M)
    (rows : ∀ r : Fin M, (∀ p : ℕ, p.Prime → p^3∣M → ¬p^3∣r.val) →
      ∃ A B D : ℤ[X], A^3+B^3+D^3=
        C (if Good (r.val:ℤ) then 1 else 27)*(C (M:ℤ)*X+C (r.val:ℤ))) :
    ∀ n : ℤ, Good n → IsSumOfThreeCubes n := by
  apply sufficient
  intro m _ free
  let r : Fin M := ⟨m%M,Nat.mod_lt _ hM⟩
  have dec : r.val+M*(m/M)=m := Nat.mod_add_div m M
  have ok (p : ℕ) (hp : p.Prime) (pM : p^3∣M) (pr : p^3∣r.val) : False := by
    apply free p hp
    rw [← dec]
    exact dvd_add pr (dvd_mul_of_dvd_left pM _)
  obtain ⟨A,B,D,h⟩ := rows r ok
  have ei : (r.val:ℤ)+(M:ℤ)*(m/M:ℕ)=(m:ℤ) := by exact_mod_cast dec
  have congr : (r.val:ℤ) ≡ (m:ℤ) [ZMOD 9] := by
    obtain ⟨k,hk⟩ := nine
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(k:ℤ)*(m/M:ℕ),?_⟩
    have hc : (M:ℤ)=9*(k:ℤ) := by exact_mod_cast hk
    linear_combination -ei+(m/M:ℕ)*hc
  have eqgood : Good (r.val:ℤ) ↔ Good (m:ℤ) := by
    unfold Good
    constructor
    · intro h h'; exact h (h'.imp congr.trans congr.trans)
    · intro h h'; exact h (h'.imp congr.symm.trans congr.symm.trans)
  let t : ℤ := (m/M:ℕ)
  have hv := congrArg (eval t) h
  simp only [eval_add,eval_mul,eval_pow,eval_C,eval_X] at hv
  have target : (M:ℤ)*t+(r.val:ℤ)=(m:ℤ) := by dsimp [t]; linarith
  rw [target] at hv
  by_cases gm : Good (m:ℤ)
  · simp [gm,eqgood] at hv ⊢
    exact ⟨A.eval t,B.eval t,D.eval t,hv.symm⟩
  · simp [gm,eqgood] at hv ⊢
    exact ⟨A.eval t,B.eval t,D.eval t,hv.symm⟩

#print axioms finite_rows
#print axioms sufficient
end ThreeCubesResearch.PolynomialSectionCover
