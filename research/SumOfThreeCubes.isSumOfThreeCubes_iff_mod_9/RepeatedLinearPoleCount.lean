import SquarefreePoleContent
import PolynomialValueSize
import Mathlib.Algebra.Order.Interval.Finset.Basic

/-! At a fixed squarefree denominator the linear parameter belonging to a
repeated rational pole divides the chart content. A remaining polynomial
of degree s therefore contributes only O(T) distinct squarefree denominators
up to T^s, regardless of its other factors. -/
noncomputable section
namespace ThreeCubesResearch.RepeatedLinearPoleCount
open Polynomial Finset
open scoped Classical

def Occurs (K : ℤ→ℤ) (F : ℤ→ℤ[X]) (R : ℤ) (D : ℕ) : Prop :=
  Squarefree D ∧ ∃ u v g : ℤ, u≠0 ∧ g≠0 ∧ g∣R ∧ u^2∣K u ∧
    K u*(F u).eval v=g*(D:ℤ)

private theorem endpoints {z R : ℤ} (h : z∣R) (nz : R≠0) :
    z∈Finset.Icc (-|R|) |R| := by
  have abs : |z|≤|R| := by
    simpa only [← Int.natCast_natAbs] using
      (show (z.natAbs:ℤ)≤(R.natAbs:ℤ) by exact_mod_cast Int.natAbs_le_of_dvd_ne_zero h nz)
  exact Finset.mem_Icc.mpr (abs_le.mp abs)

theorem count (K : ℤ→ℤ) (F : ℤ→ℤ[X]) {R : ℤ} (rn : R≠0) {s : ℕ} (sp : 0<s)
    (deg : ∀ u : ℤ, u≠0 → u∣R → (F u).natDegree=s) :
    ∃ C : ℕ, ∀ T : ℕ, 0<T →
      ((range (T^s+1)).filter fun D => Occurs K F R D).card≤C*(T+1) := by
  classical
  let S := Finset.Icc (-|R|) |R|
  have bound (u : ℤ) : ∃ B : ℕ, u≠0 → u∣R → ∀v : ℤ, v.natAbs^s≤B+2*((F u).eval v).natAbs := by
    by_cases a : u≠0 ∧ u∣R
    · have eqn := deg u a.1 a.2
      have nz : F u≠0 := by intro z;rw [z,natDegree_zero] at eqn;omega
      obtain ⟨B,b⟩ := PolynomialValueSize.degree_bound (F u) nz
      exact ⟨B,fun _ _ v => eqn ▸ b v⟩
    · exact ⟨0,fun hn hd => (a ⟨hn,hd⟩).elim⟩
  choose coef spec using bound
  let B := (∑ u ∈ S,coef u)+2*R.natAbs+1
  have bp : 0<B := by dsimp [B];omega
  refine ⟨S.card*S.card*(2*B+1),?_⟩
  intro T tp
  let V := Finset.Icc (-(B*T:ℕ):ℤ) (B*T:ℕ)
  let out (z : (ℤ×ℤ)×ℤ) := (K z.1.1*(F z.1.1).eval z.1.2 / z.2).natAbs
  have sub : ((range (T^s+1)).filter fun D => Occurs K F R D) ⊆ ((S ×ˢ V) ×ˢ S).image out := by
    intro D h
    obtain ⟨dsmall,dsq,u,v,g,un,gn,cap,rr,raw⟩ := mem_filter.mp h
    have dT : D≤T^s := Nat.lt_succ_iff.mp (mem_range.mp dsmall)
    have dpos := dsq.ne_zero
    have uc : u∣R := by
      apply (SquarefreePoleContent.int_divides_content (D:=(D:ℤ)) (by simpa only [Int.natAbs_natCast] using dsq) _).trans cap
      rw [←raw]
      exact rr.trans (dvd_mul_right ..)
    have su : u∈S := endpoints uc rn
    have sg : g∈S := endpoints cap rn
    have gr := Int.natAbs_le_of_dvd_ne_zero cap rn
    have ku : K u≠0 := by
      intro zero
      rw [zero,zero_mul] at raw
      exact (mul_ne_zero gn (by exact_mod_cast dpos)) raw.symm
    have eqn := congrArg Int.natAbs raw
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at eqn
    have value : ((F u).eval v).natAbs≤R.natAbs*T^s := calc
      _ ≤ (K u).natAbs*((F u).eval v).natAbs := Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr ku)
      _ = _ := eqn
      _ ≤ _ := Nat.mul_le_mul gr dT
    have cu := single_le_sum (f:=coef) (fun z _ => Nat.zero_le (coef z)) su
    have sb : v.natAbs^s≤B*T^s := calc
      _ ≤ coef u+2*((F u).eval v).natAbs := spec u un uc v
      _ ≤ (∑ z∈S,coef z)*T^s+2*(R.natAbs*T^s) :=
        Nat.add_le_add (cu.trans (Nat.le_mul_of_pos_right _ (pow_pos tp _))) (Nat.mul_le_mul_left 2 value)
      _ ≤ _ := by dsimp [B];ring_nf;omega
    have vp : v.natAbs≤B*T := by
      apply (Nat.pow_le_pow_iff_left sp.ne').mp
      rw [mul_pow]
      exact sb.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow sp.ne' _))
    have hv : |v|≤(B*T:ℕ) := by rw [←Int.natCast_natAbs];exact_mod_cast vp
    refine mem_image.mpr ⟨((u,v),g),mem_product.mpr ⟨mem_product.mpr ⟨su,mem_Icc.mpr (abs_le.mp hv)⟩,sg⟩,?_⟩
    simp [out,raw,Int.mul_ediv_cancel_left _ gn]
  apply (card_le_card sub).trans
  apply card_image_le.trans
  rw [card_product,card_product]
  have size : V.card=2*(B*T)+1 := by simp [V,Int.card_Icc];omega
  rw [size]
  nlinarith only [Nat.zero_le (S.card*S.card*T),Nat.zero_le (S.card*S.card*(2*B))]

#print axioms count
end ThreeCubesResearch.RepeatedLinearPoleCount
