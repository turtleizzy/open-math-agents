import RadialGridSieve
import Mathlib.Data.ZMod.Units

/-! Uniform one-line residue count in the radial square sieve. -/
namespace ThreeCubesResearch.RadialGridSieve
open Finset

private theorem square_count (p : ℕ) [NeZero p] :
    ((univ : Finset (ZMod p)).image (fun x => x^2)).card≤p/2+1 := by
  classical
  let out := (range (p/2+1)).image (fun i : ℕ => (i:ZMod p)^2)
  have incl : (univ : Finset (ZMod p)).image (fun x => x^2) ⊆ out := by
    intro t ht
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    by_cases low : x.val≤p/2
    · exact mem_image.mpr ⟨x.val,mem_range.mpr (by omega),by simp⟩
    · have xn : x≠0 := fun h => low (by simp [h])
      let : NeZero x := ⟨xn⟩
      have le : (-x).val≤p/2 := by rw [ZMod.val_neg_of_ne_zero];have := x.val_lt;omega
      exact mem_image.mpr ⟨(-x).val,mem_range.mpr (by omega),by simp⟩
  exact (card_le_card incl).trans ((card_image_le : out.card ≤ _).trans_eq (card_range _))

open Classical in
theorem count_scales {p : ℕ} [Fact p.Prime] (inert : p%3=2) (c A B : ZMod p)
    (ca : c*A≠0) :
    ((univ : Finset (ZMod p)).filter (fun k => k≠0 ∧ ∃ w : ZMod p,
      w^2=c*k^3*(A-B*k^9))).card≤p/2+1 := by
  classical
  have hp : p.Prime := Fact.out
  have cop3 : (p-1).Coprime 3 :=
    Nat.coprime_comm.mp (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega))
  have co : (Nat.card (ZMod p)ˣ).Coprime 9 := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp]
    simpa using cop3.pow_right 2
  have inj := (Nat.Coprime.pow_left_bijective (G:=(ZMod p)ˣ) co).1
  let phi (k : ZMod p) := c*A/k^9-c*B
  apply le_trans _ (square_count p)
  apply card_le_card_of_injOn phi
  · intro k mem
    obtain ⟨hk,w,hw⟩ := (mem_filter.mp mem).2
    exact mem_image.mpr ⟨w/k^6,mem_univ _,by dsimp [phi];linear_combination conic_injection hk hw⟩
  · intro k hk l hl same
    obtain ⟨kn,w,hw⟩ := (mem_filter.mp hk).2
    obtain ⟨ln,z,hz⟩ := (mem_filter.mp hl).2
    have v : (w/k^6)^2=(z/l^6)^2 := by
      dsimp [phi] at same
      linear_combination (conic_injection kn hw) - (conic_injection ln hz) + same
    have poweq := separates ca kn ln hw hz v
    let x := (isUnit_iff_ne_zero.mpr kn).unit
    let y := (isUnit_iff_ne_zero.mpr ln).unit
    have eq : x^9=y^9 := Units.ext (by simpa [x,y] using poweq)
    exact congrArg Units.val (inj eq)

#print axioms count_scales
end ThreeCubesResearch.RadialGridSieve
