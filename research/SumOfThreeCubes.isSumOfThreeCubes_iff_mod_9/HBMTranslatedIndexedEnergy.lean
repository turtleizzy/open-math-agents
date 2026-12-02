import HBMTranslatedResidueGraph

/-! Passage from the original double sum on two primitive integral rows to
the Fourier energies (5.3). The auxiliary condition may be *any* bounded
full-modulus periodic function. Nonprimitive images in fixed trace charts
are retained, even at primes dividing the determinant. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedIndexedEnergy
open Finset Matrix HBMTranslatedGridParseval HBMTranslatedResidueGraph HBMTranslatedIndexedWedge
  HBMTranslatedPrimitiveTriples HBMTranslatedLatticeBox HBMTranslatedLatticeChart HBMTranslatedSmallCRT
open scoped Classical Matrix
variable {α β : Type*}

def mass {Q : ℕ} (U : Finset α) (f : α→Grid Q 3) (a : α→ℂ) (r : Grid Q 3) :=
  ∑ x∈U.filter (fun x => f x=r),a x

theorem aggregate {Q : ℕ} [NeZero Q] (U : Finset α) (f : α→Grid Q 3) (a : α→ℂ) (F : Grid Q 3→ℂ) :
    (∑ r,mass U f a r*F r)=∑ x∈U,a x*F (f x) := by
  have e (r : Grid Q 3) : mass U f a r*F r=∑ x∈U.filter (fun x => f x=r),a x*F (f x) := by
    rw [mass,sum_mul];apply sum_congr rfl;intro x hx;rw [(mem_filter.1 hx).2]
  simp_rw [e];exact sum_fiberwise_of_maps_to (fun x _ => mem_univ (f x)) _

theorem double {Q : ℕ} [NeZero Q] (U : Finset α) (V : Finset β) (f : α→Grid Q 3) (g : β→Grid Q 3)
    (a : α→ℂ) (b : β→ℂ) (ρ : Grid Q 3→Grid Q 3→ℂ) :
    (∑ r,∑ s,ρ r s*mass U f a r*mass V g b s)=∑ x∈U,∑ y∈V,ρ (f x) (g y)*a x*b y := by
  have rhs (r) : (∑ s,ρ r s*mass U f a r*mass V g b s)=mass U f a r*(∑ y∈V,b y*ρ r (g y)) := by
    rw [←aggregate V g b (ρ r),mul_sum]
    apply sum_congr rfl;intro s _;ring
  simp_rw [rhs]
  rw [aggregate]
  apply sum_congr rfl;intro x _;rw [mul_sum]
  apply sum_congr rfl;intro y _;ring

theorem lower_cast {m Q : ℕ} [NeZero Q] (dvd : m∣Q) (x : ℤ) : (((x:ZMod Q).val):ZMod m)=x := by
  have h := congrArg (ZMod.castHom dvd (ZMod m)) (ZMod.natCast_zmod_val (x:ZMod Q))
  simpa only [map_natCast,map_intCast] using h

/-- Uniform upper bound for two arbitrary finite arrays in genuine primitive
coordinates. Q is the full modulus, which may be any positive multiple
of the wedge modulus n. The determinant loss is independent of Q and n. -/
theorem bound {Q n : ℕ} [NeZero Q] (np : 0<n) (div : n∣Q) (A : Mat) (det : A.det≠0)
    (U : Finset α) (V : Finset β) (x : α→Vec) (y : β→Vec) (a : α→ℂ) (b : β→ℂ)
    (px : ∀ s∈U,content (x s)=1) (py : ∀ t∈V,content (y t)=1)
    (ρ : Grid Q 3→Grid Q 3→ℂ) (unit : ∀ r s,‖ρ r s‖≤1)
    (wedge : ∀ s∈U,∀ t∈V,ρ (residue Q (x s)) (residue Q (y t))≠0 → minors n (A *ᵥ x s) (A *ᵥ y t)) :
    ‖∑ s∈U,∑ t∈V,ρ (residue Q (x s)) (residue Q (y t))*a s*b t‖ ≤
      (A.det.natAbs:ℝ)^4/(2*(n:ℝ)^2)*
      ((∑ w : Grid Q 3,‖∑ s∈U,a s*base w (residue Q (x s))‖^2)+
       (∑ w : Grid Q 3,‖∑ t∈V,b t*base w (residue Q (y t))‖^2)) := by
  let m := red A n
  let k := bad A n
  obtain ⟨mp,fac,bd⟩ := moduli A np det
  letI : NeZero m := ⟨mp.ne'⟩
  have md : m∣Q := dvd_trans ⟨k,fac.symm⟩ div
  let f (s) := residue Q (x s)
  let g (t) := residue Q (y t)
  let mask (r s : Grid Q 3) := if r∈U.image f ∧ s∈V.image g then ρ r s else 0
  have kept (s) (hs : s∈U) (t) (ht : t∈V) : mask (f s) (g t)=ρ (f s) (g t) :=
    if_pos ⟨mem_image_of_mem f hs,mem_image_of_mem g ht⟩
  have un (r s) : ‖mask r s‖≤1 := by dsimp only [mask];split <;> simp [unit]
  have supp (r s) (h : mask r s≠0) : reach m r s := by
    by_cases good : r∈U.image f ∧ s∈V.image g
    · obtain ⟨⟨v,hv,rfl⟩,⟨w,hw,rfl⟩⟩ := And.intro (mem_image.1 good.1) (mem_image.1 good.2)
      have orig : ρ (f v) (g w)≠0 := by rwa [kept _ hv _ hw] at h
      obtain ⟨u,hu,_⟩ := unique_unit A np _ _ (px _ hv) (py _ hw) (wedge _ hv _ hw orig)
      exact ⟨u,fun i => by
        change (((y w i:ZMod Q).val):ZMod m)=(u:ZMod m)*(((x v i:ZMod Q).val):ZMod m)
        rw [lower_cast md,lower_cast md];exact (hu i).symm⟩
    · exact False.elim (h (if_neg good))
  have main := energy (Q:=Q) (m:=m) (q:=Q/m) (Nat.mul_div_cancel' md).symm mask un supp (mass U f a) (mass V g b)
  rw [double] at main
  have same : (∑ s∈U,∑ t∈V,mask (f s) (g t)*a s*b t)=(∑ s∈U,∑ t∈V,ρ (f s) (g t)*a s*b t) := by
    apply sum_congr rfl;intro s hs;apply sum_congr rfl;intro t ht;rw [kept s hs t ht]
  rw [same] at main;simp_rw [aggregate] at main
  let E := (∑ w : Grid Q 3,‖∑ s∈U,a s*base w (f s)‖^2)+(∑ w : Grid Q 3,‖∑ t∈V,b t*base w (g t)‖^2)
  have ep : 0≤E := add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have m0 : 0<(m:ℝ) := by exact_mod_cast mp
  have n0 : 0<(n:ℝ) := by exact_mod_cast np
  have facR : (m:ℝ)*k=n := by exact_mod_cast fac
  have detR : (k:ℝ)≤(A.det.natAbs:ℝ)^2 := by exact_mod_cast bd
  apply main.trans
  change E/(2*(m:ℝ)^2)≤(A.det.natAbs:ℝ)^4/(2*(n:ℝ)^2)*E
  have q : (1:ℝ)/(2*(m:ℝ)^2)=(k:ℝ)^2/(2*(n:ℝ)^2) := by field_simp;rw [←facR];ring
  rw [div_eq_mul_one_div E,mul_comm _ (1/(2*(m:ℝ)^2)),q]
  apply mul_le_mul_of_nonneg_right _ ep
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [←pow_mul] using pow_le_pow_left₀ (Nat.cast_nonneg k) detR 2

#print axioms aggregate
#print axioms double
#print axioms bound
end ThreeCubesResearch.HBMTranslatedIndexedEnergy
