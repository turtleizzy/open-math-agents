import HBMTranslatedFareyPairs

/-! Local multiplicity of three-dimensional reduced rational frequencies.
This proves the determinant form of Heath-Brown (2001), §13, (13.3). -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedFareyCluster
open Finset HBMTranslatedFareyPairs

abbrev Row := ℕ × (Fin 3 → ℕ)

def Reduced (v : Row) : Prop :=
  v.1.Coprime ((v.2 0).gcd ((v.2 1).gcd (v.2 2)))

private theorem denom_dvd {v : Row} (hv : Reduced v) (m : ℕ)
    (h : ∀ i, v.1 ∣ m*v.2 i) : v.1∣m := by
  apply hv.dvd_of_dvd_mul_right
  simpa only [Nat.gcd_mul_left] using Nat.dvd_gcd (h 0) (Nat.dvd_gcd (h 1) (h 2))

theorem equal_of_det_zero {v w : Row} (vr : Reduced v) (wr : Reduced w)
    (vp : 0<v.1) (h : ∀ i,det v.1 (v.2 i) w.1 (w.2 i)=0) : w=v := by
  have e (i) : w.1*v.2 i = v.1*w.2 i := by exact_mod_cast sub_eq_zero.mp (h i)
  have den : w.1=v.1 := Nat.dvd_antisymm
    (denom_dvd wr _ (fun i => (e i) ▸ dvd_mul_right ..))
    (denom_dvd vr _ (fun i => (e i).symm ▸ dvd_mul_right ..))
  apply Prod.ext den
  funext i
  have hi := e i
  rw [den] at hi
  exact (Nat.eq_of_mul_eq_mul_left vp hi).symm

private theorem close_of_same_den {r a q b c T : ℕ} (rp : 0<r)
    (hb : (det r a q b).natAbs≤T) (hc : (det r a q c).natAbs≤T) :
    |(c:ℤ)-b| < (2*T/r+1:ℕ) := by
  have ident : (r:ℤ)*((c:ℤ)-b) = det r a q b-det r a q c := by unfold det; ring
  have eq := congrArg Int.natAbs ident
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at eq
  have hdiff := Int.natAbs_add_le (det r a q b) (-det r a q c)
  rw [Int.natAbs_neg,←sub_eq_add_neg] at hdiff
  have mag : ((c:ℤ)-b).natAbs ≤2*T/r := by
    apply (Nat.le_div_iff_mul_le rp).2
    rw [Nat.mul_comm,eq]
    omega
  rw [← Int.natCast_natAbs]
  exact_mod_cast (show ((c:ℤ)-b).natAbs < 2*T/r+1 from Nat.lt_succ_of_le mag)

private theorem off_axis (v : Row) (vp : 0<v.1) (T : ℕ) (j : Fin 3) (W : Finset Row)
    (wd : ∀ w∈W,w.1≤2*v.1) (wn : ∀ w∈W,det v.1 (v.2 j) w.1 (w.2 j)≠0)
    (wc : ∀ w∈W,∀ i,(det v.1 (v.2 i) w.1 (w.2 i)).natAbs≤T) :
    W.card≤6*T*(2*T/v.1+1)^2 := by
  classical
  let k := 2*T/v.1+1
  let proj (w : Row) := (w.1,w.2 j)
  let S := W.image proj
  let tag (w : Row) : (ℕ×ℕ) × (Fin 2 → Fin k) :=
    (proj w, fun i => ⟨w.2 (j.succAbove i)%k,Nat.mod_lt _ (Nat.succ_pos _)⟩)
  have sc : S.card≤6*T := by
    apply pairs _ _ vp
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.1 hx
    exact ⟨wd _ hw,wn _ hw,wc _ hw j⟩
  have ing : Set.InjOn tag (W:Set Row) := by
    intro w hw z hz e
    have pe : proj w=proj z := congrArg Prod.fst e
    have de : w.1=z.1 := congrArg (fun x : ℕ×ℕ => x.1) pe
    have ce : w.2 j=z.2 j := congrArg Prod.snd pe
    apply Prod.ext de
    funext i
    by_cases hij : i=j
    · simpa [hij] using ce
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hij
    have me := congrArg (fun x : (ℕ×ℕ) × (Fin 2 → Fin k) => (x.2 l).val) e
    apply Nat.ModEq.eq_of_abs_lt (m:=k) me
    apply close_of_same_den vp (wc _ hw _)
    rw [de]
    exact wc _ hz _
  apply (card_le_card_of_injOn (t:=S ×ˢ (univ:Finset (Fin 2→Fin k))) tag
    (fun w hw => mem_product.2 ⟨mem_image_of_mem proj hw,mem_univ _⟩) ing).trans
  simpa [k] using sc

theorem cluster (v : Row) (vp : 0<v.1) (vr : Reduced v) (T : ℕ) (W : Finset Row)
    (wd : ∀ w∈W,w.1≤2*v.1) (wr : ∀ w∈W,Reduced w)
    (wc : ∀ w∈W,∀ i,(det v.1 (v.2 i) w.1 (w.2 i)).natAbs≤T) :
    W.card≤1+18*T*(2*T/v.1+1)^2 := by
  classical
  let slices (j : Fin 3) := W.filter fun w => det v.1 (v.2 j) w.1 (w.2 j)≠0
  have cover : W⊆{v} ∪ univ.biUnion slices := by
    intro w hw
    by_cases e : ∀ i,det v.1 (v.2 i) w.1 (w.2 i)=0
    · exact mem_union_left _ (mem_singleton.2 (equal_of_det_zero vr (wr w hw) vp e))
    push Not at e
    obtain ⟨j,hj⟩ := e
    exact mem_union_right _ (mem_biUnion.2 ⟨j,mem_univ _,mem_filter.2 ⟨hw,hj⟩⟩)
  have bound (j : Fin 3) : (slices j).card≤6*T*(2*T/v.1+1)^2 :=
    off_axis v vp T j _ (fun w hw => wd w (mem_filter.1 hw).1) (fun _ hw => (mem_filter.1 hw).2)
      (fun w hw => wc w (mem_filter.1 hw).1)
  have hs := card_biUnion_le_card_mul (univ:Finset (Fin 3)) slices _ (fun j _ => bound j)
  have hu := (card_le_card cover).trans (card_union_le _ _)
  simp only [card_singleton,card_univ,Fintype.card_fin] at hu hs
  calc
    _ ≤ 1+3*(6*T*(2*T/v.1+1)^2) := hu.trans (Nat.add_le_add_left hs 1)
    _ = _ := by ring
#print axioms cluster
end ThreeCubesResearch.HBMTranslatedFareyCluster
