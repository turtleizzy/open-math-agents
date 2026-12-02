import HBMTranslatedPrimitiveTripleTail
import HBMTranslatedSmallCRT

/-! The small-denominator part of Heath-Brown (2001), §13 and HBM (2004),
§5. A uniform residue sum bound for the unfiltered coefficient suffices
after the primitive restriction; the tail is explicit in its mean square. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedLowDenominator
open Finset ArithmeticFunction HBMTranslatedPrimitiveTriples HBMTranslatedSmallCRT
open scoped ArithmeticFunction.Moebius

private theorem phased_slice {q h D : ℕ} [NeZero q] (hp : 0<h) (hd : h≤D) (U : Finset Vec)
    (a : Vec→ℂ) (P : (Fin 3→ZMod q)→ℂ) (unit : ∀ b,‖P b‖≤1)
    (E : ℝ) (ep : 0≤E) (cancel : ∀ l : ℕ,0<l → l≤q*D → ∀ z : Fin 3→ZMod l,
      ‖∑ v ∈ U.filter (fun v => residue l v=z),a v‖≤E) :
    ‖∑ v ∈ U.filter (fun v => h∣content v),P (residue q v)*a v‖≤(q:ℝ)^3*E := by
  classical
  let s := U.filter fun v => h∣content v
  have e : (∑ v ∈ s,P (residue q v)*a v) =
      ∑ b : Fin 3→ZMod q,P b*∑ v ∈ U.filter (fun v => residue q v=b ∧ h∣content v),a v := by
    rw [←sum_fiberwise_of_maps_to (t:=univ) (fun v (_ : v∈s) => mem_univ (residue q v))]
    apply sum_congr rfl
    intro b _
    rw [mul_sum]
    have same : s.filter (fun v => residue q v=b) = U.filter (fun v => residue q v=b ∧ h∣content v) := by
      ext; simp [s,and_comm,and_assoc,and_left_comm]
    rw [same]
    exact sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2.1]
  change ‖∑ v ∈ s,P (residue q v)*a v‖≤_
  rw [e]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _b : Fin 3→ZMod q,E := by
      apply sum_le_sum
      intro b _
      rw [norm_mul]
      simpa using mul_le_mul (unit b) (slice hp hd (NeZero.pos q) U a b E ep cancel)
        (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
    _ = _ := by simp [ZMod.card]

private theorem small_eq (U : Finset Vec) (D : ℕ) (p : ∀ v∈U,content v≠0) (f : Vec→ℂ) :
    (∑ v ∈ U,(smallWeight D v:ℂ)*f v)=
      ∑ h ∈ Icc 1 D,(μ h:ℂ)*∑ v ∈ U.filter (fun v => h∣content v),f v := by
  classical
  calc
    _ = ∑ v ∈ U,∑ h ∈ Icc 1 D,(if h∣content v then (μ h:ℂ) else 0)*f v := by
      apply sum_congr rfl
      intro v hv
      rw [←sum_mul,small_expansion D v (p v hv)]
      push_cast
      rfl
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro h _
      rw [mul_sum,sum_filter]
      simp only [ite_mul,zero_mul]

theorem low {q D B : ℕ} [NeZero q] (dp : 0<D) (U : Finset Vec) (nz : ∀ v∈U,v≠0)
    (bv : ∀ v∈U,∀ i,(v i).natAbs≤B) (a : Vec→ℂ)
    (P : (Fin 3→ZMod q)→ℂ) (unit : ∀ b,‖P b‖≤1) (E : ℝ) (ep : 0≤E)
    (cancel : ∀ l : ℕ,0<l → l≤q*D → ∀ z : Fin 3→ZMod l,
      ‖∑ v ∈ U.filter (fun v => residue l v=z),a v‖≤E) :
    ‖∑ v ∈ U.filter (fun v => content v=1),P (residue q v)*a v‖ ≤
      (D:ℝ)*q^3*E+Real.sqrt (6912*(B:ℝ)^3/D)*Real.sqrt (∑ v ∈ U,‖a v‖^2) := by
  classical
  let f (v : Vec) := P (residue q v)*a v
  have pos (v) (hv : v∈U) := (content_bounds (nz v hv) (bv v hv)).1.ne'
  have trunc : ‖∑ v ∈ U,(smallWeight D v:ℂ)*f v‖≤(D:ℝ)*q^3*E := by
    rw [small_eq U D pos f]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _h ∈ Icc 1 D,(q:ℝ)^3*E := by
        apply sum_le_sum
        intro h hh
        have hm : ‖(μ h:ℂ)‖≤1 := by rcases moebius_eq_or h with e|e|e <;> simp [e]
        rw [norm_mul]
        simpa using mul_le_mul hm (phased_slice (mem_Icc.1 hh).1 (mem_Icc.1 hh).2 U a P unit E ep cancel)
          (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
      _ = _ := by simp [mul_assoc]
  have tail := HBMTranslatedPrimitiveTripleTail.tail_norm dp U nz bv f
  have en : (∑ v ∈ U,‖f v‖^2)≤∑ v ∈ U,‖a v‖^2 := by
    apply sum_le_sum
    intro v _
    apply pow_le_pow_left₀ (norm_nonneg _)
    change ‖P (residue q v)*a v‖≤_
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_right (unit _) (norm_nonneg (a v))
  have parts : (∑ v ∈ U.filter (fun v => content v=1),f v)=
      (∑ v ∈ U,(smallWeight D v:ℂ)*f v)+(∑ v ∈ U,(remainder D v:ℂ)*f v) := by
    rw [sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro v _
    rw [←add_mul,←Int.cast_add,←split]
    split_ifs <;> simp
  change ‖∑ v ∈ U.filter (fun v => content v=1),f v‖≤_
  rw [parts]
  exact (norm_add_le ..).trans (add_le_add trunc (tail.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt en) (Real.sqrt_nonneg _))))
#print axioms low
end ThreeCubesResearch.HBMTranslatedLowDenominator
