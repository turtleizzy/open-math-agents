import HBMTranslatedLogarithmicStrip
import HBMTranslatedPolynomialBoundary

/-! A codimension-one lattice count for arbitrary real linear combinations
of three logarithms of multivariate polynomials. This permits irrational
unit logarithms and either archimedean signature of a cubic number field. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedLogarithmicFace
open Finset Polynomial HBMTranslatedGridBoundary HBMTranslatedPolynomialBoundary
open scoped Classical Polynomial
variable {n : ℕ}

def value (a : Fin 3→ℝ) (p : Fin 3→Form n) (x : Grid n) := ∑ i,a i*Real.log (atGrid (p i) x)
def gradient (a : Fin 3→ℝ) (p : Fin 3→Form n) (x : Grid n) (j : Fin n) :=
  ∑ i,a i*(atGrid (MvPolynomial.pderiv j (p i)) x/atGrid (p i) x)

/-- The level, positive derivative scale, and lattice size may all vary. -/
theorem regular (a : Fin 3→ℝ) (p : Fin 3→Form n) (B H : ℝ) (bp : 0<B) :
    ∃ C : ℕ,∀ (T : ℕ) (U : Finset (Grid n)) (s z : ℝ),0<s →
    (∀ x∈U,∀ i,(x i).natAbs≤T) → (∀ x∈U,∀ i,atGrid (p i) x≠0) →
    (∀ x∈U,|value a p x-z|≤H*s) → (∀ x∈U,∃ j,B*s≤|gradient a p x j|) →
    U.card≤C*(2*T+1)^(n-1) := by
  choose bd bdh using fun i => line_degrees (p i)
  let d := univ.sup bd
  have dd (i j x) : (line j x (p i)).natDegree≤d := (bdh i j x).trans (le_sup (f:=bd) (mem_univ i))
  let m := ⌈4*H/B⌉₊+1
  have mp : 0< m := Nat.succ_pos _
  have mh : 4*H≤(m:ℝ)*B := (div_le_iff₀ bp).1 ((Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_succ _)))
  refine ⟨n*((9*d+1)*m),?_⟩
  intro T U s z sp ht safe thin grad
  let S (j : Fin n) := U.filter (fun x => B*s≤|gradient a p x j|)
  have cover : U⊆univ.biUnion S := by
    intro x hx;obtain ⟨j,hj⟩ := grad x hx
    exact mem_biUnion.2 ⟨j,mem_univ _,mem_filter.2 ⟨hx,hj⟩⟩
  apply (card_le_card cover).trans (card_biUnion_le.trans _)
  calc
    _ ≤ ∑ _j : Fin n,(2*T+1)^(n-1)*((9*d+1)*m) := by
      apply sum_le_sum
      intro j _
      apply count_lines j (S j) T _ (fun x hx => ht x (mem_filter.1 hx).1)
      intro x hx F sub same
      let q (i : Fin 3) := line j x (p i)
      let L := F.image (fun y => y j)
      have valid (v : ℤ) (hv : v∈L) : (∀ i,(q i).eval (v:ℝ)≠0) ∧
          |HBMTranslatedLogarithmicStrip.value a q v-z|≤H*s ∧ B*s≤|HBMTranslatedLogarithmicStrip.gradient a q v| := by
        obtain ⟨y,hy,rfl⟩ := mem_image.1 hv
        obtain ⟨uy,sl⟩ := mem_filter.1 (sub hy)
        have eq (i) := line_eval (p i) j x y (same y hy)
        have de (i) : (q i).derivative.eval (y j:ℝ)=atGrid (MvPolynomial.pderiv j (p i)) y := by
          dsimp only [q];rw [line_derivative,line_eval _ _ _ _ (same y hy)]
        exact ⟨fun i => (eq i).symm ▸ safe y uy i,
          by simpa only [HBMTranslatedLogarithmicStrip.value,q,eq,value] using thin y uy,
          by simpa only [HBMTranslatedLogarithmicStrip.gradient,de,gradient,q,eq] using sl⟩
      have width : 2*(H*s)≤(B*s)/2*m := by linarith only [mul_le_mul_of_nonneg_right mh sp.le]
      exact HBMTranslatedLogarithmicStrip.lattice a q d (fun i => dd i j x) L (mul_pos bp sp) m mp width z
        (fun v hv => (valid v hv).2.1) (fun v hv => (valid v hv).1) (fun v hv => (valid v hv).2.2)
    _ = _ := by simp;ring

#print axioms regular
end ThreeCubesResearch.HBMTranslatedLogarithmicFace
