import HBMTranslatedFactorPairsEnergy
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Transfer of the full Fourier energy to the fixed finite-index coordinate
chart in HBM 2004 §4. Its determinant may share primes with the modulus. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedLatticeChart
open Finset Matrix ZMod AddChar HBMTranslatedGridParseval HBMTranslatedIntegerCube
  HBMTranslatedPrimitiveTriples HBMTranslatedSmallCRT HBMTranslatedFactorPairsEnergy
open scoped Matrix

abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ
def localMatrix (A : Mat) (m : ℕ) := A.map (Int.castRingHom (ZMod m))

private theorem mul_val {m k : ℕ} [NeZero m] (kp : 0<k) {a b : ZMod m}
    (eq : (k:ZMod m)*a=k*b) (quo : k*a.val/m=k*b.val/m) : a=b := by
  have e : ((k*a.val:ℕ):ZMod m)=(k*b.val:ℕ) := by simpa using eq
  have rem := (ZMod.natCast_eq_natCast_iff ..).1 e
  have l := Nat.mod_add_div (k*a.val) m
  have r := Nat.mod_add_div (k*b.val) m
  apply ZMod.val_injective
  apply Nat.eq_of_mul_eq_mul_left kp
  rw [quo] at l
  exact (l.symm.trans (by rw [show (k*a.val)%m=(k*b.val)%m from rem];exact r))

theorem fiber {m : ℕ} [NeZero m] (A : Mat) (nz : A.det≠0) (w : Grid m 3) :
    (univ.filter fun b : Grid m 3 => localMatrix A m *ᵥ b=w).card≤A.det.natAbs^3 := by
  classical
  let k := A.det.natAbs
  have kp : 0<k := Int.natAbs_pos.2 nz
  let proj (b : Grid m 3) (i : Fin 3) : Fin k :=
    ⟨k*(b i).val/m,(Nat.div_lt_iff_lt_mul (NeZero.pos m)).2
      (Nat.mul_lt_mul_of_pos_left (b i).val_lt kp)⟩
  let S := univ.filter fun b : Grid m 3 => localMatrix A m *ᵥ b=w
  have inj : Set.InjOn proj (S : Set (Grid m 3)) := by
    intro x hx y hy eq
    have same := (mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm
    let M := localMatrix A m
    have adj := congrArg (fun v : Grid m 3 => M.adjugate *ᵥ v) same
    change M.adjugate *ᵥ (M *ᵥ x)=M.adjugate *ᵥ (M *ᵥ y) at adj
    simp only [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec] at adj
    have det : M.det=(A.det:ZMod m) := ((Int.castRingHom (ZMod m)).map_det A).symm
    funext i
    have di := congrFun adj i
    change M.det*x i=M.det*y i at di
    rw [det] at di
    have eqk : (k:ZMod m)*x i=k*y i := by
      obtain pos|neg := Int.natAbs_eq A.det
      · have c : (A.det:ZMod m)=((k:ℤ):ZMod m) := congrArg (fun z : ℤ => (z:ZMod m)) pos
        rw [Int.cast_natCast] at c
        rw [c] at di
        exact di
      · have c : (A.det:ZMod m)=((-(k:ℤ):ℤ):ZMod m) := congrArg (fun z : ℤ => (z:ZMod m)) neg
        rw [Int.cast_neg,Int.cast_natCast] at c
        rw [c,neg_mul,neg_mul,neg_inj] at di
        exact di
    exact mul_val kp eqk (congrArg Fin.val (congrFun eq i))
  calc
    S.card ≤ (univ : Finset (Fin 3→Fin k)).card :=
      card_le_card_of_injOn proj (fun _ _ => mem_univ _) inj
    _ = _ := by simp [k]

theorem modular_energy {m : ℕ} [NeZero m] {ι : Type*} (A : Mat) (nz : A.det≠0)
    (S : Finset ι) (x : ι→Grid m 3) (a : ι→ℂ) :
    (∑ b : Grid m 3,‖∑ t ∈ S,a t*base b (localMatrix A m *ᵥ x t)‖^2) ≤
      (A.det.natAbs:ℝ)^3*∑ b : Grid m 3,‖∑ t ∈ S,a t*base b (x t)‖^2 := by
  let M := localMatrix A m
  have eq (b v : Grid m 3) : base b (M *ᵥ v)=base (Mᵀ *ᵥ b) v := by
    have base_dot (s t : Grid m 3) : base s t=stdAddChar (s ⬝ᵥ t) := by
      simp only [base,dotProduct,Fin.prod_univ_three,Fin.sum_univ_three,map_add_eq_mul]
    rw [base_dot,base_dot,dotProduct_mulVec,mulVec_transpose]
  simp_rw [show ∀ (b : Grid m 3) t,base b (localMatrix A m *ᵥ x t)=base (Mᵀ *ᵥ b) (x t) from fun b t => eq b (x t)]
  have count (b : Grid m 3) : (univ.filter fun v : Grid m 3 => Mᵀ *ᵥ v=b).card≤A.det.natAbs^3 := by
    change (univ.filter fun v : Grid m 3 => localMatrix Aᵀ m *ᵥ v=b).card≤_
    simpa only [det_transpose] using (fiber Aᵀ (by simpa only [det_transpose] using nz) b)
  simpa only [Nat.cast_pow] using HBMTranslatedLargeSieveTransfer.cells _ _ count
    (fun b : Grid m 3 => ‖∑ t ∈ S,a t*base b (x t)‖^2) (fun _ => sq_nonneg _)

theorem residue_sum {m : ℕ} [NeZero m] (F : (Fin 3→ℕ)→ℝ) :
    (∑ b ∈ residues m,F b)=∑ b : Grid m 3,F (fun i => (b i).val) := by
  classical
  let emit (v : Grid m 3) := fun i => (v i).val
  have inj : Function.Injective emit := fun _ _ eq => funext (fun i => ZMod.val_injective m (congrFun eq i))
  have same : residues m=univ.image emit := by
    ext b
    constructor
    · intro hb
      have hi (i) := mem_range.1 (Fintype.mem_piFinset.1 hb i)
      refine mem_image.2 ⟨fun i => (b i:ZMod m),mem_univ _,?_⟩
      funext i
      exact ZMod.val_natCast_of_lt (hi i)
    · intro hb
      obtain ⟨v,_,rfl⟩ := mem_image.1 hb
      exact Fintype.mem_piFinset.2 (fun i => mem_range.2 (v i).val_lt)
  rw [same,sum_image inj.injOn]

theorem integral_energy {m : ℕ} [NeZero m] {ι : Type*} (A : Mat) (nz : A.det≠0)
    (S : Finset ι) (x : ι→Vec) (a : ι→ℂ) :
    (∑ b ∈ residues m,‖∑ t ∈ S,a t*ip (m,b) (A *ᵥ x t)‖^2) ≤
    (A.det.natAbs:ℝ)^3 * ∑ b ∈ residues m,‖∑ t ∈ S,a t*ip (m,b) (x t)‖^2 := by
  have val_phase (b : Grid m 3) (v : Vec) :
      ip (m,fun i => (b i).val) v=base b (residue m v) := by
    rw [ip_residue];simp only [chi,base,ZMod.natCast_zmod_val]
  have applyA (v : Vec) : residue m (A *ᵥ v)=localMatrix A m *ᵥ residue m v := by
    funext i
    simp [residue,localMatrix,mulVec,dotProduct]
  rw [residue_sum,residue_sum]
  simp_rw [val_phase,applyA]
  exact modular_energy A nz S (fun t => residue m (x t)) a

/-- The fixed determinant factor works simultaneously for every product modulus. -/
theorem pair_transfer {c : ℕ} (cp : 0<c) (D : Finset (ℕ×ℕ)) (positive : ∀ p∈D,0<p.1*p.2)
    {ι : Type*} (A : Mat) (nz : A.det≠0) (S : Finset ι) (x : ι→Vec) (a : ι→ℂ) :
    (∑ p ∈ D,(1:ℝ)/(p.1*p.2:ℕ)^2 * ∑ b ∈ residues (c*(p.1*p.2)),
      ‖∑ t ∈ S,a t*ip (c*(p.1*p.2),b) (A *ᵥ x t)‖^2) ≤
    (A.det.natAbs:ℝ)^3 * ∑ p ∈ D,(1:ℝ)/(p.1*p.2:ℕ)^2 * ∑ b ∈ residues (c*(p.1*p.2)),
      ‖∑ t ∈ S,a t*ip (c*(p.1*p.2),b) (x t)‖^2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  let : NeZero (c*(p.1*p.2)) := ⟨(Nat.mul_pos cp (positive p hp)).ne'⟩
  apply (mul_le_mul_of_nonneg_left (integral_energy (m:=c*(p.1*p.2)) A nz S x a) (by positivity : 0≤(1:ℝ)/(p.1*p.2:ℕ)^2)).trans_eq
  ring

#print axioms pair_transfer
#print axioms fiber
#print axioms modular_energy
end ThreeCubesResearch.HBMTranslatedLatticeChart
