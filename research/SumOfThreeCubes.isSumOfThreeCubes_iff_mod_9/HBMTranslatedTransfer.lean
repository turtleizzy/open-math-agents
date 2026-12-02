import HBMTranslatedEstimate
import Mathlib.Algebra.Polynomial.Div

/-! Connection of an oriented version of the 2004 shrinking-square estimate
to the existing translated-prime-values hypothesis. Sign reversal is needed
because the project's hypothesis has no positivity condition on the diagonal. -/
namespace ThreeCubesResearch.HBMTranslatedTransfer
open Filter Topology Polynomial PrimeDenominatorForms PrimeDenominatorClasses
open HBMTranslatedEstimate HBMTranslatedBoxes

theorem angular_choice {P : ℤ → ℤ → ℤ} {c σ : ℝ} (hc : 0<c) (hσ : 0<σ)
    (e : RelativeEstimate P c σ) (B : ℕ) :
    ∃ x y : ℝ → ℤ,
      (∀ᶠ X : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ B<p ∧ P (x X) (y X)=p ∧
        x X∈window c X ∧ y X∈window c X) ∧
      ∀ m n r s M : ℝ, M≠0 →
        Tendsto (fun X => (m*(r+M*(x X:ℝ))+n*(s+M*(y X:ℝ)))/(M*X)) atTop (𝓝 (m+n)) := by
  classical
  let Q (X : ℝ) (v : ℤ×ℤ) := ∃ p : ℕ, p.Prime ∧ B<p ∧ P v.1 v.2=p ∧
    v.1∈window c X ∧ v.2∈window c X
  have event : ∀ᶠ X : ℝ in atTop, ∃ v,Q X v := by
    filter_upwards [primes_above hσ e B] with X hX
    obtain ⟨p,x,y,hp,hl,hx,hy,eq⟩ := hX
    exact ⟨(x,y),p,hp,hl,eq,hx,hy⟩
  let v (X : ℝ) : ℤ×ℤ := if h : ∃ v,Q X v then h.choose else 0
  have ev : ∀ᶠ X in atTop,Q X (v X) := event.mono fun X he => by
    simpa only [v,dif_pos he] using he.choose_spec
  refine ⟨fun X => (v X).1,fun X => (v X).2,ev,?_⟩
  exact fun m n r s M hM => row_direction hc (ev.mono fun X ⟨_,_,_,_,l,_⟩ => l)
    (ev.mono fun X ⟨_,_,_,_,_,l⟩ => l) m n r s M hM

/-- A cubic satisfying the positive-direction hypothesis of the 2004 theorem
gives prime values above every bound on its translated lattice. -/
theorem values_of_estimate {a b c d r s : ℤ} {M : ℕ} {κ σ : ℝ} (hσ : 0<σ)
    (e : RelativeEstimate (fun x y => form a b c d (r+M*x) (s+M*y)) κ σ) (B : ℕ) :
    ∃ (p : ℕ) (x y : ℤ), p.Prime ∧ B<p ∧ form a b c d (r+M*x) (s+M*y)=p := by
  obtain ⟨_,p,x,y,hp,hl,_,_,eq⟩ := (primes_above hσ e B).exists
  exact ⟨p,x,y,hp,hl,eq⟩

/-- This hypothesis is the quantitative relative-error estimate from the published
theorem for the denominator-one translated cubic forms in the project's application.
It is not inferred from the ordinary prime number theorem. -/
theorem translated_of_oriented_estimates
    (analytic : ∀ a b c d : ℤ, a≠0 → IsCoprime a d → Irreducible (polynomial a b c d) →
      0<form a b c d 1 1 → ∀ (M : ℕ) (r s : ℤ), M≠0 →
      (∀ p : ℕ, p.Prime → ∃ x y : ℤ, ¬(p:ℤ)∣form a b c d (r+M*x) (s+M*y)) →
      ∃ κ σ : ℝ, 0<κ ∧ 0<σ ∧ RelativeEstimate (fun x y => form a b c d (r+M*x) (s+M*y)) κ σ) :
    TranslatedPrimeValues := by
  intro a b c d ha hcop hirr M r s hm fixed B
  have deg : (polynomial a b c d).natDegree=3 := by
    have ha' : (a:ℚ)≠0 := by exact_mod_cast ha
    unfold polynomial
    compute_degree!
  have diag : form a b c d 1 1≠0 := by
    intro hz
    apply hirr.not_isRoot_of_natDegree_ne_one (by omega) (x:=(1:ℚ))
    have hc := congrArg (Int.castRingHom ℚ) hz
    simp [form] at hc
    simpa [Polynomial.IsRoot,polynomial] using hc
  rcases lt_or_gt_of_ne diag with hneg|hpos
  · have formneg (x y : ℤ) : form (-a) (-b) (-c) (-d) (-r+M*x) (-s+M*y)=
        form a b c d (r+M*(-x)) (s+M*(-y)) := by unfold form; ring
    have eneg : polynomial (-a) (-b) (-c) (-d)= -polynomial a b c d := by
      unfold polynomial; simp only [Int.cast_neg,map_neg]; ring
    have ineg : Irreducible (polynomial (-a) (-b) (-c) (-d)) := by
      rw [eneg]
      have hassoc : Associated (polynomial a b c d) (-(polynomial a b c d)) := ⟨-1,by simp⟩
      exact hassoc.irreducible_iff.mp hirr
    have cneg : IsCoprime (-a) (-d) := hcop.neg_left.neg_right
    have fneg : 0<form (-a) (-b) (-c) (-d) 1 1 := by simp only [form,one_pow,mul_one] at hneg ⊢; linarith
    obtain ⟨κ,σ,_,hσ,e⟩ := analytic (-a) (-b) (-c) (-d) (neg_ne_zero.mpr ha) cneg ineg fneg M (-r) (-s) hm (by
      intro p hp
      obtain ⟨u,v,h⟩ := fixed p hp
      exact ⟨-u,-v,by rw [formneg,neg_neg,neg_neg]; exact h⟩)
    obtain ⟨p,x,y,hp,hB,eq⟩ := values_of_estimate hσ e B
    exact ⟨p,-x,-y,hp,hB,(formneg x y).symm.trans eq⟩
  · obtain ⟨_,_,_,hσ,e⟩ := analytic a b c d ha hcop hirr hpos M r s hm fixed
    exact values_of_estimate hσ e B

#print axioms translated_of_oriented_estimates
#print axioms angular_choice
end ThreeCubesResearch.HBMTranslatedTransfer
