import HBMTranslatedRationalLargeSieve
import HBMTranslatedFrequencyReduction
import HBMTranslatedSmallCRT

/-! The large sieve applies to coefficients supported on any translated
integer cube, including negative coordinates. Frequencies depend only on
the residues of the cube coordinates, as used in the low frequency estimate. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedIntegerCube
open Finset HBMTranslatedFareyCluster HBMTranslatedGridAbel HBMTranslatedGridParseval
  HBMTranslatedRationalLargeSieve HBMTranslatedPrimitiveTriples HBMTranslatedSmallCRT
  HBMTranslatedFrequencyReduction ZMod AddChar

def ip (w : Row) (v : Vec) : ℂ := ∏ i,e ((w.2 i:ℝ)/w.1)^(v i)

theorem ip_norm (w : Row) (v : Vec) : ‖ip w v‖=1 := by simp [ip,norm_prod,norm_zpow,e_unit]

def chi {q : ℕ} [NeZero q] (b : Fin 3→ℕ) (z : Fin 3→ZMod q) : ℂ :=
  ∏ i,stdAddChar ((b i:ZMod q)*z i)

theorem chi_unit {q : ℕ} [NeZero q] (b : Fin 3→ℕ) (z : Fin 3→ZMod q) : ‖chi b z‖=1 := by
  simp only [chi,norm_prod,show ∀ x : ZMod q,‖stdAddChar x‖=1 from fun x => Circle.norm_coe _,prod_const_one]

theorem ip_residue {q : ℕ} [NeZero q] (b : Fin 3→ℕ) (v : Vec) :
    ip (q,b) v=chi b (residue q v) := by
  apply prod_congr rfl
  intro i _
  have eg : e ((b i:ℝ)/q)=stdAddChar (b i:ZMod q) := by
    have e0 := stdAddChar_coe (N:=q) (b i:ℤ)
    rw [Int.cast_natCast] at e0
    rw [e0,e];congr 1;push_cast;ring
  change e ((b i:ℝ)/q)^(v i)=_
  rw [eg,←map_zsmul_eq_zpow,zsmul_eq_mul,mul_comm]
  rfl

theorem ip_reduce {w : Row} (p : 0<w.1) (v : Vec) : ip w v=ip (reduce w) v := by
  have c : (common w:ℝ)≠0 := by exact_mod_cast (common_pos p).ne'
  apply prod_congr rfl
  intro i _
  have num : (w.2 i:ℝ)=(common w:ℝ)*(reduce w).2 i := by
    exact_mod_cast (congrArg (fun z : Row => z.2 i) (recover w)).symm
  have den : (w.1:ℝ)=(common w:ℝ)*(reduce w).1 := by
    exact_mod_cast (congrArg Prod.fst (recover w)).symm
  rw [num,den,mul_div_mul_left _ _ c]

variable {S : ℕ} [NeZero S]
def lift (z : Vec) (x : Grid S 3) : Vec := fun i => z i+(x i).val

def extension (z : Vec) (U : Finset Vec) (a : Vec→ℂ) (x : Grid S 3) : ℂ :=
  if lift z x∈U then a (lift z x) else 0

theorem lift_inj (z : Vec) : Function.Injective (lift (S:=S) z) := by
  intro x y eq
  funext i
  apply ZMod.val_injective
  exact_mod_cast add_left_cancel (congrFun eq i)

theorem grid_sum {M : Type*} [AddCommMonoid M] (z : Vec) (U : Finset Vec)
    (bounds : ∀ w∈U,∀ i,z i≤w i ∧ w i<z i+S) (f : Vec→M) :
    (∑ x : Grid S 3,if lift z x∈U then f (lift z x) else 0) = ∑ v ∈ U,f v := by
  let A := univ.filter fun x : Grid S 3 => lift z x∈U
  have eq : A.image (lift z)=U := by
    ext v
    constructor
    · rintro h;obtain ⟨x,hx,rfl⟩ := mem_image.1 h;exact (mem_filter.1 hx).2
    · intro hv
      let x : Grid S 3 := fun i => ((v i-z i).toNat:ZMod S)
      have recovers : lift z x=v := by
        funext i
        obtain ⟨lo,hi⟩ := bounds _ hv i
        have p : (v i-z i).toNat<S := by omega
        change z i+(((v i-z i).toNat:ZMod S).val:ℤ)=v i
        rw [ZMod.val_natCast_of_lt p,Int.toNat_of_nonneg (by omega)]
        ring
      exact mem_image.2 ⟨x,mem_filter.2 ⟨mem_univ _,recovers ▸ hv⟩,recovers⟩
  rw [←sum_filter]
  conv_rhs => rw [←eq,sum_image (lift_inj z).injOn]

theorem translated (z : Vec) (U : Finset Vec) (bounds : ∀ w∈U,∀ i,z i≤w i ∧ w i<z i+S)
    (a : Vec→ℂ) (w : Row) :
    ‖∑ v ∈ U,a v*ip w v‖ = ‖∑ x : Grid S 3,extension z U a x*phase w x‖ := by
  have term (x : Grid S 3) : ip w (lift z x)=ip w z*phase w x := by
    simp only [ip,phase,lift,←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    have nz : e ((w.2 i:ℝ)/w.1)≠0 := (norm_ne_zero_iff.1 (by rw [e_unit];norm_num))
    rw [zpow_add₀ nz,zpow_natCast]
  rw [←grid_sum z U bounds (fun v => a v*ip w v)]
  have eq : (∑ x : Grid S 3,if lift z x∈U then a (lift z x)*ip w (lift z x) else 0) =
      ip w z*(∑ x : Grid S 3,extension z U a x*phase w x) := by
    rw [mul_sum];apply sum_congr rfl
    intro x _
    by_cases mem : lift z x∈U <;> simp [extension,mem,term,mul_left_comm,mul_comm]
  rw [eq,norm_mul,ip_norm,one_mul]

theorem extension_energy (z : Vec) (U : Finset Vec) (bounds : ∀ w∈U,∀ i,z i≤w i ∧ w i<z i+S)
    (a : Vec→ℂ) : (∑ x : Grid S 3,‖extension z U a x‖^2)=∑ v ∈ U,‖a v‖^2 := by
  rw [←grid_sum z U bounds (fun v => ‖a v‖^2)]
  apply sum_congr rfl
  intro x _
  by_cases mem : lift z x∈U <;> simp [extension,mem]

#print axioms translated
end ThreeCubesResearch.HBMTranslatedIntegerCube
