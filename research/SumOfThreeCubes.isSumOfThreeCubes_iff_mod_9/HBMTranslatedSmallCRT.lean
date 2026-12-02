import HBMTranslatedPrimitiveTriples

/-! For the small-common-divisor terms in the low frequency estimate, an
intersection of the two congruences is empty or one class modulo lcm(q,h).
This includes noncoprime q,h, and all signed coordinates. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedSmallCRT
open Finset HBMTranslatedPrimitiveTriples

def residue (q : ℕ) (v : Vec) (i : Fin 3) : ZMod q := v i

private theorem lcm_int (q h : ℕ) (z : ℤ) :
    ((q.lcm h:ℕ):ℤ)∣z ↔ (q:ℤ)∣z ∧ (h:ℤ)∣z := by
  simp only [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Nat.lcm_dvd_iff]

theorem same (q h : ℕ) (u v : Vec) (hu : h∣content u) :
    residue q v=residue q u ∧ h∣content v ↔ residue (q.lcm h) v=residue (q.lcm h) u := by
  have uv (i) := (dvd_iff h u).1 hu i
  constructor
  · rintro ⟨eq,hv⟩
    funext i
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).2
    exact (lcm_int ..).2 ⟨(ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun eq i),
      dvd_sub (uv i) ((dvd_iff ..).1 hv i)⟩
  · intro e
    have both (i) := (lcm_int ..).1 ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun e i))
    constructor
    · funext i
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub ..).2 (both i).1
    · apply (dvd_iff ..).2
      intro i
      simpa using dvd_sub (uv i) (both i).2

theorem slice {q h D : ℕ} (hp : 0<h) (hd : h≤D) (qp : 0<q) (U : Finset Vec)
    (a : Vec→ℂ) (b : Fin 3→ZMod q) (E : ℝ) (ep : 0≤E)
    (cancel : ∀ l : ℕ,0<l → l≤q*D → ∀ z : Fin 3→ZMod l,
      ‖∑ v ∈ U.filter (fun v => residue l v=z),a v‖≤E) :
    ‖∑ v ∈ U.filter (fun v => residue q v=b ∧ h∣content v),a v‖≤E := by
  classical
  let s := U.filter fun v => residue q v=b ∧ h∣content v
  by_cases non : s.Nonempty
  swap
  · change ‖∑ v ∈ s,a v‖≤E
    simpa [Finset.not_nonempty_iff_eq_empty.1 non] using ep
  obtain ⟨u,hu⟩ := non
  obtain ⟨_,eq,hc⟩ := mem_filter.1 hu
  have seteq : s=U.filter (fun v => residue (q.lcm h) v=residue (q.lcm h) u) := by
    ext v
    simp only [s,mem_filter,←eq,same q h u v hc]
  change ‖∑ v ∈ s,a v‖≤E
  rw [seteq]
  apply cancel _ (Nat.lcm_pos qp hp)
  exact (Nat.lcm_le_mul qp hp).trans (Nat.mul_le_mul_left q hd)

#print axioms slice
end ThreeCubesResearch.HBMTranslatedSmallCRT
