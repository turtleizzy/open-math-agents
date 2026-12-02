import HBMTranslatedPrimitiveTriples
import Mathlib.Analysis.Complex.Norm

/-! Exact removal of the prescribed wedge content in HBM 2004 (4.16).
The congruence restrictions may depend on the first divisor d. They are
encoded in its arbitrary complex coefficients. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedMobiusSeparation
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius Classical

theorem indicator {m d H : ℕ} (mp : 0< m) (dp : 0<d) (high : m≤H) :
    (∑ j∈Icc 1 H,if d*j∣m then (μ j:ℂ) else 0)=if m=d then 1 else 0 := by
  rw [←sum_filter]
  by_cases dm : d∣m
  · obtain ⟨r,rfl⟩ := dm
    have rp : 0<r := Nat.pos_of_mul_pos_left mp
    have seteq : (Icc 1 H).filter (fun j => d*j∣d*r)=r.divisors := by
      ext j
      simp only [mem_filter,mem_Icc,Nat.mem_divisors]
      constructor
      · rintro ⟨_,z⟩;exact ⟨(Nat.mul_dvd_mul_iff_left dp).1 z,rp.ne'⟩
      · rintro ⟨z,_⟩
        have jr := Nat.le_of_dvd rp z
        exact ⟨⟨Nat.pos_of_dvd_of_pos z rp,jr.trans ((Nat.le_mul_of_pos_left _ dp).trans high)⟩,
          Nat.mul_dvd_mul_left _ z⟩
    rw [seteq]
    have eq : d*r=d ↔ r=1 := by
      constructor
      · intro h;exact Nat.eq_of_mul_eq_mul_left dp (by simpa using h : d*r=d*1)
      · rintro rfl;simp
    simp only [eq]
    have identity : ∑ j∈r.divisors,μ j=if r=1 then 1 else 0 := by
      rw [←coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]
    exact_mod_cast identity
  · have emp : (Icc 1 H).filter (fun j => d*j∣m)=∅ := eq_empty_iff_forall_notMem.2 (by
      intro j hj;exact dm (dvd_trans (dvd_mul_right ..) (mem_filter.1 hj).2))
    have ne : m≠d := fun e => dm (e ▸ dvd_rfl)
    simp [emp,ne]

variable {α : Type*}

def part (P : Finset α) (m : α→ℕ) (g : ℕ→α→ℂ) (d j : ℕ) :=
  ∑ p∈P.filter (fun p => d*j∣m p),g d p

theorem exact_sum (P : Finset α) (m : α→ℕ) (g : ℕ→α→ℂ) (H d : ℕ)
    (dp : 0<d) (height : ∀ p∈P,0< m p ∧ m p≤H) :
    (∑ p∈P.filter (fun p => m p=d),g d p)=∑ j∈Icc 1 H,(μ j:ℂ)*part P m g d j := by
  classical
  simp only [part,sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl;intro p hp
  have eq (j : ℕ) : (μ j:ℂ)*(if d*j∣m p then g d p else 0)=(if d*j∣m p then (μ j:ℂ) else 0)*g d p := by
    split <;> simp
  simp_rw [eq]
  rw [←sum_mul,indicator (height p hp).1 dp (height p hp).2]
  split <;> simp

/-- Sum of norms after replacing equality by divisibility. The lower
part uses the norms of complete signed class sums. Only the upper part
is bounded by the sum of absolute values of individual coefficients. -/
theorem truncate (P : Finset α) (m : α→ℕ) (g : ℕ→α→ℂ) (A : Finset ℕ) (H B : ℕ)
    (dp : ∀ d∈A,0<d) (height : ∀ p∈P,0< m p ∧ m p≤H) :
    (∑ d∈A,‖∑ p∈P.filter (fun p => m p=d),g d p‖)≤
     (∑ t∈(A×ˢIcc 1 H).filter (fun t => t.1*t.2<B),‖part P m g t.1 t.2‖)+
      ∑ t∈(A×ˢIcc 1 H),∑ p∈P,‖if B≤t.1*t.2 ∧ t.1*t.2∣m p then g t.1 p else 0‖ := by
  have mu_le (j : ℕ) : ‖(μ j:ℂ)‖≤1 := by rw [Complex.norm_intCast];exact_mod_cast (abs_moebius_le_one (n:=j))
  have first (d) (hd : d∈A) : ‖∑ p∈P.filter (fun p => m p=d),g d p‖≤∑ j∈Icc 1 H,‖part P m g d j‖ := by
    rw [exact_sum P m g H d (dp d hd) height]
    exact (norm_sum_le ..).trans (sum_le_sum (fun j _ => by rw [norm_mul];exact (mul_le_mul_of_nonneg_right (mu_le j) (norm_nonneg _)).trans_eq (one_mul _)))
  apply (sum_le_sum first).trans
  rw [←sum_product']
  let T := A×ˢIcc 1 H
  have split := sum_filter_add_sum_filter_not T (fun t => t.1*t.2<B) (fun t => ‖part P m g t.1 t.2‖)
  rw [←split]
  apply add_le_add le_rfl
  rw [sum_filter]
  apply sum_le_sum;intro t ht
  by_cases e : B≤t.1*t.2
  · simp only [not_lt_of_ge e,not_false_eq_true,if_true,e,true_and]
    unfold part;rw [sum_filter]
    exact norm_sum_le ..
  · simp [lt_of_not_ge e,e]

#print axioms indicator
#print axioms exact_sum
#print axioms truncate
end ThreeCubesResearch.HBMTranslatedMobiusSeparation
