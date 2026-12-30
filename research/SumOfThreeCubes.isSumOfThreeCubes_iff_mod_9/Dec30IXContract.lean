import Dec30IXNormalize

/-! Descending an inseparable solution of a two-cube equation. -/
namespace ThreeCubesResearch.IX.AS

open Polynomial
noncomputable section
variable {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]


omit [CharP k p] in
lemma fd : (X^p-X:k[X]).natDegree = p := by
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow,natDegree_X]
  exact (Fact.out : p.Prime).one_lt

omit [CharP k p] in
lemma f_ne : (X^p-X:k[X]) ≠ 0 := by
  intro hh
  have hh' := fd (k:=k) p
  rw [hh,natDegree_zero] at hh'
  exact (Fact.out : p.Prime).ne_zero hh'.symm

lemma descend (h : ℕ) (hp : p=3*h+1) (P D : k[X]) (hd : D≠0)
    (he : expand k p P = (X^p-X)*D^3) :
    ∃ E : k[X], E≠0 ∧ E.natDegree<D.natDegree ∧ P=(X^p-X)*E^3 := by
  let F : k[X] := X^p-X
  have hf : F ≠ 0 := f_ne p
  have hf' : expand k p F=F^p := by
    unfold F
    rw [map_sub,map_pow,expand_X,sub_pow_expChar]
  have hh : F ∣ expand k p P - P := by
    have hdv := sub_dvd_eval_sub (X^p:k[X]) X (P.map C)
    rw [eval_map, eval_map] at hdv
    change F ∣ P.comp (X^p) - P.comp X at hdv
    rw [comp_X] at hdv
    exact hdv
  have he1 : expand k p P = F*D^3 := he
  obtain ⟨Q,hQ⟩ := (dvd_sub_right (show F ∣ expand k p P from ⟨_,he1⟩)).mp hh
  have hd3 : D^3 = (F^h)^3 * expand k p Q := by
    rw [hQ,map_mul,hf'] at he1
    apply mul_left_cancel₀ hf
    rw [← he1,← mul_assoc,← pow_mul, mul_comm F, ← pow_succ, show h*3+1=p by omega]
  obtain ⟨d,hd'⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 3≠0)).mp
    (show (F^h)^3 ∣ D^3 from ⟨_,hd3⟩)
  have he2 : d^3=expand k p Q := by
    rw [hd',mul_pow] at hd3
    exact mul_left_cancel₀ (pow_ne_zero 3 (pow_ne_zero _ hf)) hd3
  have hd0 : derivative d=0 := by
    rw [← derivative_pow_eq_zero (three (k:=k) p h hp),he2,derivative_expand,
      CharP.cast_eq_zero k[X] p, zero_mul,mul_zero]
  let E := contract p d
  have a : expand k p E=d := expand_contract p hd0 (Fact.out : p.Prime).ne_zero
  have hne : d ≠ 0 := by intro e; simp [hd',e] at hd
  refine ⟨E, by intro e; rw [e,map_zero] at a; exact hne a.symm,?_,?_⟩
  · rw [hd',natDegree_mul (pow_ne_zero _ hf) hne,natDegree_pow, show F.natDegree = p from fd p, ← a,natDegree_expand]
    have h0 := (Fact.out : p.Prime).two_le
    have h1 : 0<h := by omega
    nlinarith
  · have he3 : Q=E^3 := by
      apply expand_injective (Fact.out : p.Prime).pos
      rw [map_pow,a,he2]
    rw [hQ,he3]

#print axioms descend

end

end ThreeCubesResearch.IX.AS
