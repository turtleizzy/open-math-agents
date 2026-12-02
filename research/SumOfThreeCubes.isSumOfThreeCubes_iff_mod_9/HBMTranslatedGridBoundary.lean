import HBMTranslatedLagrangeStrip

/-! An explicit codimension-one lattice count for polynomial boundary strips
with a nonvanishing gradient. Its hypotheses are in terms of the ordinary
polynomials obtained by freezing all but one coordinate. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedGridBoundary
open Finset Polynomial HBMTranslatedLagrangeStrip
open scoped Classical Polynomial
abbrev Grid (n : ℕ) := Fin n→ℤ

/-- Each occupied coordinate line contributes at most B vertices,
independently of the analytic property that supplies B. -/
theorem count_lines {n : ℕ} (j : Fin n) (U : Finset (Grid n)) (T B : ℕ)
    (ht : ∀ x∈U,∀ i,(x i).natAbs≤T)
    (per_line : ∀ x∈U,∀ F⊆U,(∀ y∈F,∀ i,i≠j → y i=x i) → (F.image (fun y => y j)).card≤B) :
    U.card≤(2*T+1)^(n-1)*B := by
  classical
  let Side := {i : Fin n // i≠j}
  let tag (x : Grid n) (i : Side) := (x i:ZMod (2*T+1))
  have common {x y : Grid n} (hx : x∈U) (hy : y∈U) (h : tag y=tag x) (i) (ne : i≠j) : y i=x i := by
    let t : Side := ⟨i,ne⟩
    have eq := congrFun h t
    have dvd : ((2*T+1:ℕ):ℤ)∣y i-x i := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1
      rw [Int.cast_sub,sub_eq_zero];exact eq
    by_contra different
    have lower := Nat.le_of_dvd (Int.natAbs_pos.2 (sub_ne_zero.2 different)) (Int.natAbs_dvd_natAbs.2 dvd)
    simp only [Int.natAbs_natCast] at lower
    have first := ht x hx i
    have second := ht y hy i
    omega
  calc
    _ = ∑ a : Side→ZMod (2*T+1),(U.filter (fun x => tag x=a)).card :=
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ ≤ ∑ _a : Side→ZMod (2*T+1),B := by
      apply sum_le_sum
      intro a _
      let F := U.filter (fun x => tag x=a)
      by_cases empty : F.Nonempty
      · obtain ⟨x,hx⟩ := empty
        obtain ⟨ux,tx⟩ := mem_filter.1 hx
        let project (x : Grid n) := x j
        have inj : Set.InjOn project (F:Set (Grid n)) := by
          intro y hy v hv eq
          obtain ⟨uy,ty⟩ := mem_filter.1 hy
          obtain ⟨uv,tv⟩ := mem_filter.1 hv
          funext i
          by_cases ne : i=j
          · simpa only [ne] using eq
          · exact common uv uy (ty.trans tv.symm) i ne
        rw [←show (F.image project).card=F.card from card_image_of_injOn inj]
        apply per_line x ux F (filter_subset ..)
        intro y hy
        obtain ⟨uy,ty⟩ := mem_filter.1 hy
        exact common ux uy (ty.trans tx.symm)
      · change F.card≤_;rw [not_nonempty_iff_eq_empty.1 empty];simp
    _ = _ := by
      have s : Fintype.card Side=n-1 := by
        change Fintype.card {i : Fin n // ¬i=j}=n-1
        rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fin]
      simp [s]

/-- For a fixed coordinate direction, a thickened polynomial level surface
with sufficiently large derivative has at most `m*d` entries on each line. -/
theorem axis {n : ℕ} (j : Fin n) (U : Finset (Grid n)) (T d m : ℕ) (mp : 0< m)
    {c H : ℝ} (width : (d+1:ℕ)*(2*H)<(m:ℝ)*c) (z : ℝ)
    (ht : ∀ x∈U,∀ i,(x i).natAbs≤T)
    (slice : ∀ x∈U,∃ P : ℝ[X],P.natDegree≤d ∧ ∀ y∈U,(∀ i,i≠j → y i=x i) →
      |P.eval (y j:ℝ)-z|≤H ∧ c≤|P.derivative.eval (y j:ℝ)|) :
    U.card≤(2*T+1)^(n-1)*(m*d) := by
  apply count_lines j U T (m*d) ht
  intro x hx F sub common
  obtain ⟨P,degree,sg⟩ := slice x hx
  have valid (v : ℤ) (hv : v∈F.image (fun y => y j)) : |P.eval (v:ℝ)-z|≤H ∧ c≤|P.derivative.eval (v:ℝ)| := by
    obtain ⟨y,hy,rfl⟩ := mem_image.1 hv
    exact sg y (sub hy) (common y hy)
  exact lattice _ P d m mp degree width z (fun v hv => (valid v hv).1) (fun v hv => (valid v hv).2)

/-- Full lattice boundary. A sufficiently large partial derivative can belong
to a different coordinate at each vertex. -/
theorem boundary {n : ℕ} (U : Finset (Grid n)) (T d m : ℕ) (mp : 0< m)
    {c H : ℝ} (width : (d+1:ℕ)*(2*H)<(m:ℝ)*c) (z : ℝ)
    (G : Grid n→Fin n→ℝ) (ht : ∀ x∈U,∀ i,(x i).natAbs≤T)
    (deriv : ∀ x∈U,∃ j,c≤|G x j|)
    (slice : ∀ j,∀ x∈U,∃ P : ℝ[X],P.natDegree≤d ∧ ∀ y∈U,(∀ i,i≠j → y i=x i) →
      |P.eval (y j:ℝ)-z|≤H ∧ P.derivative.eval (y j:ℝ)=G y j) :
    U.card≤n*(2*T+1)^(n-1)*(m*d) := by
  let S (j : Fin n) := U.filter (fun x => c≤|G x j|)
  have cover : U⊆univ.biUnion S := by
    intro x hx;obtain ⟨j,hj⟩ := deriv x hx
    exact mem_biUnion.2 ⟨j,mem_univ _,mem_filter.2 ⟨hx,hj⟩⟩
  apply (card_le_card cover).trans (card_biUnion_le.trans _)
  calc
    _ ≤ ∑ _j : Fin n,(2*T+1)^(n-1)*(m*d) := by
      apply sum_le_sum
      intro j _
      apply axis j (S j) T d m mp width z (fun x hx => ht x (mem_filter.1 hx).1)
      intro x hx
      obtain ⟨P,deg,h⟩ := slice j x (mem_filter.1 hx).1
      refine ⟨P,deg,?_⟩
      intro y hy rad
      obtain ⟨thin,eq⟩ := h y (mem_filter.1 hy).1 rad
      exact ⟨thin,eq.symm ▸ (mem_filter.1 hy).2⟩
    _ = _ := by simp [mul_assoc]

#print axioms boundary
end ThreeCubesResearch.HBMTranslatedGridBoundary
