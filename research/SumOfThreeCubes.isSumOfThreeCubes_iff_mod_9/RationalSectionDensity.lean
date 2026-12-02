import SectionHomogeneousLevel
import SquarefreeSliceDensity

/-! Zero density of the positive integral values of a reduced rational
three-cube formula, allowing any rational argument and rational scaling. -/
namespace ThreeCubesResearch.RationalSectionDensity
open Polynomial SectionProjectiveCharts

noncomputable def second (D : ℤ[X]) (k : ℕ) (b : ℤ) : ℤ[X] :=
  MvPolynomial.eval₂Hom C ![X,C b] (D.homogenize k)

theorem specialization (D : ℤ[X]) (k : ℕ) (a b : ℤ) :
    (second D k b).eval a=value D k a b := by
  let H := MvPolynomial.eval₂Hom (C (R:=ℤ)) ![X,C b]
  have cp : (evalRingHom a).comp H=MvPolynomial.eval ![a,b] := by
    ext i
    · simp [H]
    · fin_cases i <;> simp [H]
  exact DFunLike.congr_fun cp (D.homogenize k)

theorem nonconstant (D : ℤ[X]) (k : ℕ) (dd : D.natDegree≤k) (pos : D.natDegree≠0)
    (b : ℤ) (nb : b≠0) : (second D k b).natDegree≠0 := by
  intro z
  have eq := eq_C_of_natDegree_eq_zero z
  have const (t : ℤ) : (value D k (t*b) b:ℚ)=(value D k (0*b) b:ℚ) := by
    rw [←specialization,←specialization,eq]
    simp
  have mult (t : ℤ) : ((value D k (t*b) b:ℤ):ℚ)=((D.eval t:ℤ):ℚ)*(b:ℚ)^k := by
    rw [SectionHomogeneousLevel.rat_value D k dd _ b nb,Int.cast_mul,mul_div_cancel_right₀ _
      (by exact_mod_cast nb : (b:ℚ)≠0)]
    rw [show ((D.map (Int.castRingHom ℚ)).eval (t:ℚ))=((D.eval t:ℤ):ℚ) from
      eval_map_apply (Int.castRingHom ℚ) t]
  have ce : D=C (D.eval 0) := Polynomial.funext (fun t => by
    have e := const t
    rw [mult,mult] at e
    have n := mul_right_cancel₀ (pow_ne_zero k (by exact_mod_cast nb : (b:ℚ)≠0)) e
    simpa only [eval_C] using (Int.cast_injective (α:=ℚ) n))
  exact pos (by rw [ce,natDegree_C])

theorem zero_density (A : Fin 3 → ℤ[X]) (D : ℤ[X]) (k : ℕ) (j : Fin 3)
    (da : ∀ i,(A i).natDegree≤k+1) (top : (A j).coeff (k+1)≠0)
    (dd : D.natDegree≤k) (pole : D.natDegree≠0) (eq : ∑ i,(A i)^3=X*D^3)
    (reduced : ∀ g : ℚ[X], (∀ i,g∣(A i).map (Int.castRingHom ℚ)) →
      IsCoprime g (D.map (Int.castRingHom ℚ))) :
    let S := {n : ℕ | ∃ (t s : ℚ) (v : Fin 3 → ℤ),
      (D.map (Int.castRingHom ℚ)).eval t≠0 ∧ (∀ i,(v i:ℚ)=
        s*((A i).map (Int.castRingHom ℚ)).eval t/(D.map (Int.castRingHom ℚ)).eval t) ∧
      ∑ i,(v i)^3=(n:ℤ)}
    ∀ q : ℕ, 0<q → ∃ N : ℕ, ∀ B≥N, q*SquarefreeSliceDensity.count S B≤B := by
  classical
  let f := Int.castRingHom ℚ
  have rat : ∑ i,((A i).map f)^3=X*(D.map f)^3 := by
    have h := congrArg (Polynomial.mapRingHom f) eq
    simpa [Fin.sum_univ_three] using h
  obtain ⟨L,nL,cert⟩ := ReducedSectionCertificate.uniform_certificate A _ (k+1) j da top rat reduced
  let P := fun a b i => value (A i) (k+1) a b
  have lev (a b : ℤ) : ∑ i,(P a b i)^3=a*b^2*((second D k b).eval a)^3 := by
    rw [specialization]; exact SectionHomogeneousLevel.level A D k da dd eq a b
  have theorem' := SquarefreeSliceDensity.section_density_zero L nL (second D k)
    (nonconstant D k dd pole) P lev cert
  dsimp only
  intro q hq
  obtain ⟨N,hN⟩ := theorem' q hq
  refine ⟨N,fun B hB => le_trans (Nat.mul_le_mul_left q (Finset.card_le_card ?_)) (hN B hB)⟩
  intro n hn
  obtain ⟨ir,nn,t,s,v,nt,ev,en⟩ := Finset.mem_filter.mp hn
  have nb : (t.den:ℤ)≠0 := by exact_mod_cast t.den_ne_zero
  have qb : (t.den:ℚ)≠0 := by exact_mod_cast t.den_ne_zero
  apply Finset.mem_filter.mpr
  refine ⟨ir,nn,t.num,(t.den:ℤ),s/((D.map f).eval t*(t.den:ℚ)^(k+1)),v,t.isCoprime_num_den,?_,en⟩
  intro i
  rw [ev i]
  dsimp only [P]
  rw [SectionHomogeneousLevel.rat_value _ _ (da i) _ _ nb,Int.cast_natCast,t.num_div_den]
  change s*((A i).map f).eval t/(D.map f).eval t=_
  field_simp
  <;> ring

#print axioms specialization
#print axioms nonconstant
#print axioms zero_density
end ThreeCubesResearch.RationalSectionDensity
