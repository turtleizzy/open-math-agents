import HBMTranslatedIndexedWedge
import HBMTranslatedGridParseval

/-! Direct physical-residue energy bound. Grouping the two coefficient
arrays modulo the complete modulus before taking absolute values handles
every additional periodic congruence and an arbitrary finite-index trace
chart. Neither the reduced modulus nor the lifting degree must be coprime. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedResidueGraph
open Finset HBMTranslatedGridParseval
open scoped Classical

def reach {Q : ℕ} (m : ℕ) (r s : Grid Q 3) := ∃ l : (ZMod m)ˣ,
    ∀ i,((s i).val:ZMod m)=(l:ZMod m)*((r i).val:ZMod m)

theorem reach_symm {Q m : ℕ} {r s : Grid Q 3} (h : reach m r s) : reach m s r := by
  obtain ⟨l,hl⟩ := h
  exact ⟨l⁻¹,fun i => by rw [hl,←mul_assoc,Units.inv_mul,one_mul]⟩

theorem degree {Q m q : ℕ} [NeZero Q] [NeZero m] (factor : Q=m*q)
    (r : Grid Q 3) (S : Finset (Grid Q 3)) (support : ∀ s∈S,reach m r s) :
    S.card≤ m*q^3 := by
  classical
  choose u hu using fun s : S => support s.val s.property
  let tile (s : S) (i : Fin 3) : Fin q := ⟨(s.val i).val/m,(Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 (by rw [Nat.mul_comm,←factor];exact (s.val i).val_lt)⟩
  let tag (s : S) := (u s,tile s)
  have inj : Function.Injective tag := by
    intro a b h
    have units : u a=u b := congrArg Prod.fst h
    apply Subtype.ext;funext i;apply ZMod.val_injective
    have congr : ((a.val i).val:ZMod m)=(b.val i).val := by rw [hu a,hu b,units]
    have rem := (ZMod.natCast_eq_natCast_iff ..).1 congr
    have quot := congrArg Fin.val (congrFun (congrArg Prod.snd h) i)
    change (a.val i).val/m=(b.val i).val/m at quot
    have z := Nat.mod_add_div (a.val i).val m
    rw [quot,show (a.val i).val%m=(b.val i).val%m from rem] at z
    exact z.symm.trans (Nat.mod_add_div ..)
  have size := Fintype.card_le_of_injective tag inj
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at size
  have us : Fintype.card (ZMod m)ˣ≤ m := by
    simpa only [ZMod.card] using Fintype.card_le_of_injective (fun u : (ZMod m)ˣ => (u:ZMod m)) Units.val_injective
  exact size.trans (Nat.mul_le_mul_right _ us)

theorem schur {I J : Type*} [Fintype I] [Fintype J] (D : ℕ) (ρ : I→J→ℂ)
    (unit : ∀ i j,‖ρ i j‖≤1) (rows : ∀ i,(univ.filter fun j => ρ i j≠0).card≤D)
    (cols : ∀ j,(univ.filter fun i => ρ i j≠0).card≤D) (a : I→ℂ) (b : J→ℂ) :
    2*‖∑ i,∑ j,ρ i j*a i*b j‖ ≤ D*((∑ i,‖a i‖^2)+∑ j,‖b j‖^2) := by
  have first : ‖∑ i,∑ j,ρ i j*a i*b j‖≤∑ i,∑ j,‖ρ i j*a i*b j‖ :=
    (norm_sum_le ..).trans (sum_le_sum fun _ _ => norm_sum_le ..)
  have both (i j) : 2*‖ρ i j*a i*b j‖≤(if ρ i j≠0 then ‖a i‖^2 else 0)+(if ρ i j≠0 then ‖b j‖^2 else 0) := by
    by_cases h : ρ i j=0
    · simp [h]
    · simp only [if_pos h,norm_mul]
      have v := mul_le_mul_of_nonneg_right (unit i j) (mul_nonneg (norm_nonneg (a i)) (norm_nonneg (b j)))
      nlinarith only [v,sq_nonneg (‖a i‖-‖b j‖)]
  have left (i) : (∑ j,if ρ i j≠0 then ‖a i‖^2 else 0)≤D*‖a i‖^2 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul];gcongr;exact_mod_cast rows i
  have right (j) : (∑ i,if ρ i j≠0 then ‖b j‖^2 else 0)≤D*‖b j‖^2 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul];gcongr;exact_mod_cast cols j
  apply (mul_le_mul_of_nonneg_left first (by norm_num : (0:ℝ)≤2)).trans
  simp_rw [mul_sum]
  apply (sum_le_sum fun i _ => sum_le_sum fun j _ => both i j).trans
  simp_rw [sum_add_distrib]
  rw [sum_comm (f:=fun i j => if ρ i j≠0 then ‖b j‖^2 else 0),mul_add,mul_sum,mul_sum]
  exact add_le_add (sum_le_sum fun i _ => left i) (sum_le_sum fun j _ => right j)

/-- A full-modulus kernel supported on the unit relation modulo m has
bilinear energy at most (2m²)⁻¹ times the sum of both Fourier energies.
The constant is independent of the residual multiplicity Q/m. -/
theorem energy {Q m q : ℕ} [NeZero Q] [NeZero m] (factor : Q=m*q)
    (ρ : Grid Q 3→Grid Q 3→ℂ) (unit : ∀ r s,‖ρ r s‖≤1)
    (support : ∀ r s,ρ r s≠0 → reach m r s) (a b : Grid Q 3→ℂ) :
    ‖∑ r,∑ s,ρ r s*a r*b s‖ ≤
      ((∑ w,‖∑ r,a r*base w r‖^2)+(∑ w,‖∑ s,b s*base w s‖^2))/(2*(m:ℝ)^2) := by
  have bound := schur (m*q^3) ρ unit
    (fun r => degree factor r _ (fun s hs => support r s (mem_filter.1 hs).2))
    (fun s => degree factor s _ (fun r hr => reach_symm (support r s (mem_filter.1 hr).2))) a b
  have mp : (0:ℝ)< m := by exact_mod_cast NeZero.pos m
  have qp : (0:ℝ)<q := by
    have h := NeZero.pos Q
    rw [factor] at h;exact_mod_cast Nat.pos_of_mul_pos_left h
  rw [parseval,parseval]
  apply (le_div_iff₀ (by positivity)).2
  push_cast at bound
  have power := mul_le_mul_of_nonneg_right bound (sq_nonneg (m:ℝ))
  have ee : (Q:ℝ)=(m:ℝ)*q := by exact_mod_cast factor
  rw [ee]
  linarith only [power,show (2*‖∑ r,∑ s,ρ r s*a r*b s‖)*(m:ℝ)^2=‖∑ r,∑ s,ρ r s*a r*b s‖*(2*(m:ℝ)^2) by ring,
    show ((m:ℝ)*q^3*((∑ i,‖a i‖^2)+∑ i,‖b i‖^2))*m^2=((m:ℝ)*q)^3*(∑ i,‖a i‖^2)+((m:ℝ)*q)^3*(∑ i,‖b i‖^2) by ring]

#print axioms energy
#print axioms degree
#print axioms schur
end ThreeCubesResearch.HBMTranslatedResidueGraph
