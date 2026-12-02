import HBMTranslatedNormalShell

/-! Unconditional tail for the content of a nonzero integer cross product.
Every pair is counted on the plane of its primitive normal. The count
is O(W⁶/D), with no restriction comparing D with the box radius W. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedCrossTail
open Finset Matrix HBMTranslatedPrimitiveTriples HBMTranslatedNormalPlane HBMTranslatedNormalShell
open scoped Matrix Classical

def direction (p : Vec×Vec) := normal (p.1 ⨯₃ p.2)

theorem count (P : Finset (Vec×Vec)) (D W : ℕ) (dp : 0<D)
    (height : ∀ p∈P,mag p.1≤W ∧ mag p.2≤W) (non : ∀ p∈P,p.1 ⨯₃ p.2≠0)
    (large : ∀ p∈P,D≤content (p.1 ⨯₃ p.2)) : (P.card:ℝ)≤16848*(W:ℝ)^6/D := by
  classical
  let F := P.image direction
  let T := 2*W^2/D
  let B (r : Vec) := (cube W).filter (fun x => r ⬝ᵥ x=0)
  let fibers (r : Vec) := P.filter (fun p => direction p=r)
  have in_pair (r) (p) (hp : p∈fibers r) : p.1∈B r ∧ p.2∈B r := by
    obtain ⟨up,ur⟩ := mem_filter.1 hp
    have orth := orthogonal p.1 p.2 (non p up)
    change direction p ⬝ᵥ p.1=0 ∧ direction p ⬝ᵥ p.2=0 at orth
    rw [ur] at orth
    have ht := height p up
    exact ⟨mem_filter.2 ⟨mem_cube.2 ht.1,orth.1⟩,mem_filter.2 ⟨mem_cube.2 ht.2,orth.2⟩⟩
  have cap (r) (hr : r∈F) : ((fibers r).card:ℝ)≤(18*(W:ℝ)^2/mag r)^2 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.1 hr
    have h := in_pair (direction p) p (mem_filter.2 ⟨hp,rfl⟩)
    have bnd := HBMTranslatedNormalPlane.count (direction p) (primitive (non p hp)) W (B (direction p))
      (fun x hx => (mem_filter.1 hx).2) (fun x hx => mem_cube.1 (mem_filter.1 hx).1)
      ⟨p.1,h.1,p.2,h.2,non p hp⟩
    have sub : fibers (direction p)⊆B (direction p)×ˢB (direction p) := fun q hq => mem_product.2 (in_pair _ _ hq)
    have card := card_le_card sub
    rw [card_product,←sq] at card
    exact (show ((fibers (direction p)).card:ℝ)≤((B (direction p)).card:ℝ)^2 by exact_mod_cast card).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) bnd 2)
  let idx (r : Vec) := mag r-1
  have entry (r) (hr : r∈F) : 0< mag r ∧ mag r≤T := by
    obtain ⟨p,hp,rfl⟩ := mem_image.1 hr
    have ht := height p hp
    exact ⟨mag_normal (non p hp),(Nat.le_div_iff_mul_le dp).2 ((Nat.mul_comm ..).trans_le (magnitude ht.1 ht.2 (large p hp)))⟩
  have into (r) (hr : r∈F) : idx r∈range T := by
    obtain ⟨pos,bnd⟩ := entry r hr
    apply mem_range.2;dsimp only [idx];omega
  have parts : (P.card:ℝ)=∑ r ∈ F,((fibers r).card:ℝ) := by exact_mod_cast card_eq_sum_card_image direction P
  rw [parts,←sum_fiberwise_of_maps_to into]
  have each (t : ℕ) : (∑ r ∈ F.filter (fun r => idx r=t),((fibers r).card:ℝ))≤8424*(W:ℝ)^4 := by
    let S := F.filter (fun r => idx r=t)
    have sz (r) (hr : r∈S) : mag r=t+1 := by
      obtain ⟨rf,eq⟩ := mem_filter.1 hr
      have p := (entry _ rf).1
      change mag r-1=t at eq;omega
    have sub : S⊆shell t := fun r hr => mem_shell.2 (sz r hr)
    have card : (S.card:ℝ)≤26*((t:ℝ)+1)^2 := by exact_mod_cast (card_le_card sub).trans (shell_size t)
    calc
      _ ≤ ∑ _r ∈ S,(18*(W:ℝ)^2/((t:ℝ)+1))^2 := by
        apply sum_le_sum;intro r hr
        simpa only [sz r hr,Nat.cast_add,Nat.cast_one] using cap r (mem_filter.1 hr).1
      _ = (S.card:ℝ)*(18*(W:ℝ)^2/((t:ℝ)+1))^2 := by simp
      _ ≤ (26*((t:ℝ)+1)^2)*(18*(W:ℝ)^2/((t:ℝ)+1))^2 := mul_le_mul_of_nonneg_right card (sq_nonneg _)
      _ = _ := by field_simp;ring
  have tmax : (T:ℝ)≤2*(W:ℝ)^2/D := by
    apply (le_div_iff₀ (by exact_mod_cast dp : 0<(D:ℝ))).2
    exact_mod_cast Nat.div_mul_le_self (2*W^2) D
  calc
    _ ≤ ∑ _t ∈ range T,8424*(W:ℝ)^4 := sum_le_sum (fun t _ => each t)
    _ = (T:ℝ)*(8424*(W:ℝ)^4) := by simp
    _ ≤ (2*(W:ℝ)^2/D)*(8424*(W:ℝ)^4) := mul_le_mul_of_nonneg_right tmax (by positivity)
    _ = _ := by ring

#print axioms count
end ThreeCubesResearch.HBMTranslatedCrossTail
