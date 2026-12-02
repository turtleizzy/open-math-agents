import HBMTranslatedHeckeUnitWindow
import HBMTranslatedHeckeUnitTwist

/-! The triangular window counts every unit orbit in the number
field with precisely its torsion multiplicity. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeUnitOrbits
open NumberField NumberField.Units HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckeUnitWindow Finset
open scoped Classical
variable (K : Type*) [Field K] [NumberField K]

def build (c : torsion K × (Fin (rank K)→ℤ)) : (𝓞 K)ˣ := c.1.val*∏ i,(fundSystem K i)^(c.2 i)

def unitEquiv : (torsion K × (Fin (rank K)→ℤ))≃(𝓞 K)ˣ :=
  Equiv.ofBijective (build K) <| (Function.bijective_iff_existsUnique _).2 (by
    intro u;obtain ⟨c,h,unique⟩ := exist_unique_eq_mul_prod K u
    exact ⟨c,h.symm,fun d hd => unique d hd.symm⟩)

def logCoord (i : Fin (rank K)) : Kˣ→*Multiplicative ℝ where
  toFun a := Multiplicative.ofAdd (coord K a i)
  map_one' := by
    apply Multiplicative.toAdd.injective
    change coord K 1 i=0
    have h := coord_mul K 1 1 i;rw [one_mul] at h;linarith
  map_mul' a b := coord_mul K a b i

theorem shifted (x : Kˣ) (c : torsion K × (Fin (rank K)→ℤ)) (i : Fin (rank K)) :
    coord K (x*unitMap K (unitEquiv K c)) i=coord K x i+(c.2 i:ℝ) := by
  rw [coord_mul]
  congr 1
  change (logCoord K i (unitMap K (build K c))).toAdd=_
  rw [build,map_mul,map_mul,toAdd_mul]
  have tor : (logCoord K i (unitMap K c.1.val)).toAdd=0 := coord_torsion K c.1.property i
  rw [tor,zero_add,map_prod,map_prod,toAdd_prod]
  simp only [map_zpow,toAdd_zpow,show ∀ j,(logCoord K i (unitMap K (fundSystem K j))).toAdd=if j=i then 1 else 0 from
    fun j => coord_fund K j i,zsmul_eq_mul,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]

theorem orbit (x : Kˣ) :
    (∑' u : (𝓞 K)ˣ,window (fun i => coord K (x*unitMap K u) i))=(torsionOrder K:ℝ) := by
  let _ := Fintype.ofFinite (torsion K)
  let t (i : Fin (rank K)) := coord K x i
  let U := Fintype.piFinset (fun i => indices (t i))
  rw [←(unitEquiv K).tsum_eq (fun u => window (fun i => coord K (x*unitMap K u) i))]
  simp only [shifted]
  have vanish (n : Fin (rank K)→ℤ) (non : n∉U) : window (fun i => t i+n i)=0 := by
    have h : ∃ i,n i∉indices (t i) := by by_contra! all;exact non (Fintype.mem_piFinset.2 all)
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (outside _ _ hi)
  have full : (∑ n∈U,window (fun i => t i+n i))=1 := by
    exact (tsum_eq_sum (s:=U) (L:=.unconditional _) vanish).symm.trans (partition t)
  rw [tsum_eq_sum (s:=(univ : Finset (torsion K)) ×ˢ U) (fun a out => vanish a.2 (by
    intro inU;apply out;exact mem_product.2 ⟨mem_univ _,inU⟩)),sum_product]
  change (∑ _c : torsion K,∑ n∈U,window (fun i => t i+n i))=_
  rw [full,sum_const,card_univ,nsmul_eq_mul,mul_one]
  congr 1;exact Nat.card_eq_fintype_card.symm

#print axioms shifted
#print axioms orbit
end ThreeCubesResearch.HBMTranslatedHeckeUnitOrbits
