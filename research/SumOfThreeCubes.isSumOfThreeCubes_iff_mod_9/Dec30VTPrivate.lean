import Dec30VTSeparation

/-! Every fixed Pell walk has arbitrarily long consecutive blocks with a private prime at each index. -/
namespace ThreeCubesResearch.VT.Index

open NX.Toric PellGrid WT Finset

set_option maxHeartbeats 1800000

variable {n : ℤ} {P : Test} (s : Seed n P) {p i j a L : ℕ}

theorem apart (h : p.Prime) (e : ¬p∣mask s L) (u : i<L) (v : j<L) (ne : i≠j)
    (d : p∣(markAt s (a+i)).natAbs) : ¬p∣(markAt s (a+j)).natAbs := by
  intro b
  rcases lt_or_gt_of_ne ne with k|k
  · apply separated s (j:=j-i) h e (by omega) (by omega) d
    rwa [show a+i+(j-i)=a+j by omega]
  apply separated s (j:=i-j) h e (by omega) (by omega) b
  rwa [show a+j+(i-j)=a+i by omega]

def Private (a L : ℕ) := ∀ i : ℕ, i<L →
  ∃ p : ℕ, p.Prime ∧ AP.ord p (markAt s (a+i))≠0 ∧
    ∀ j : ℕ, j<L → i≠j → ¬p∣(markAt s (a+j)).natAbs

theorem private_window (g : ∀ i : ℕ, i<L →
    Free (bad (mask s L)) (point s (a+i)).a (point s (a+i)).c) :
    Private s a L := by
  intro i y
  have c := (point s (a+i)).mixed
  have l := large (mask_pos s L) (c.row.nz c.dn).2.2 (g i y)
  obtain ⟨p,h,t⟩ := prime_away _ (mask_pos s L) l
  obtain ⟨v,w⟩ := mem_filter.mp h
  obtain ⟨k,d,_⟩ := Nat.mem_primeFactors.mp v
  have r : AP.ord p (markAt s (a+i))≠0 := mt (ZMod.natCast_eq_zero_iff _ 3).mp w
  exact ⟨p,k,r,fun j b e => apart s k t y b e d⟩

theorem many {G : ℕ → Prop} (h : ∃ a M : ℕ, 0<M ∧ ∀ j : ℕ, G (a+M*j)) (L : ℕ) :
    ∃ a M : ℕ, 0<M ∧ ∀ j : ℕ, G (a+M*j) ∧ Private s (a+M*j) L := by
  obtain ⟨a,M,b,w⟩ := free_window s h L (bad (mask s L))
  exact ⟨a,M,b,fun j => ⟨(w j).1,private_window s (w j).2⟩⟩

theorem mark_ne (i : ℕ) : markAt s i≠0 := by
  have x := (point s i).mixed
  obtain ⟨a,_,c⟩ := x.row.nz x.dn
  exact mul_ne_zero a (pow_ne_zero _ c)

theorem Private.mark (h : Private s a L) (c : ℕ → ZMod 3) :
    ∃ χ : ℤ → ZMod 3, AP.Mark χ ∧ ∀ i : ℕ, i<L → χ (markAt s (a+i))=c i := by
  unfold Private at h
  choose! q d u e using h
  let f := fun i => c i / AP.ord (q i) (markAt s (a+i))
  let χ := fun x : ℤ => ∑ i ∈ range L, f i * AP.ord (q i) x
  have t : AP.Mark χ := by
    intro x y k l
    unfold χ
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [AP.ord_mark (q i) _ _ k l,mul_add]
  refine ⟨χ,t,?_⟩
  intro i j
  unfold χ
  rw [sum_eq_single_of_mem i (mem_range.mpr j)]
  · exact div_mul_cancel₀ _ (u i j)
  intro w l a'
  rw [AP.ord,Nat.factorization_eq_zero_of_not_dvd (e w (mem_range.mp l) i j a'),
    Nat.cast_zero,mul_zero]

theorem Private.readout (h : Private s a L) (c : ℕ → ZMod 3) (B : ℕ) :
    ∃ p : ℕ, Monitor.Strong B p ∧ ∀ i : ℕ, i<L →
      (markAt s (a+i):ZMod p)≠0 ∧ (AP.Local p (markAt s (a+i)) ↔ c i=0) := by
  obtain ⟨χ,t,u⟩ := Private.mark s h c
  let S := (range L).image (fun i => markAt s (a+i))
  have z : 0∉S := by
    intro v
    obtain ⟨i,_,d⟩ := mem_image.mp v
    exact mark_ne s _ d
  obtain ⟨p,q,w⟩ := AP.realize t z B
  refine ⟨p,q,?_⟩
  intro i j
  rw [←u i j]
  exact w _ (mem_image_of_mem (fun i => markAt s (a+i)) (mem_range.mpr j))

#print axioms many
#print axioms Private.mark
#print axioms Private.readout

end ThreeCubesResearch.VT.Index
