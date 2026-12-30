import Dec30LadderSave

/-! Consecutive powers produce enough common directions to identify the curve. -/
namespace ThreeCubesResearch.Ladder

open Stride RootBarrier Block Switch

variable {p b E X Y a : ℕ} {A W Z : Vec}

theorem adjacent (pb : 0< b) (hp : p.Prime) (c : coeff A 0≠0)
    (r : Room (coeff A 0) p b E X) (e : X^(depth b)=p^a)
    (xy : X∣Y) (y : Y≤ X*p) (mod : ∀ i, (↑(X^(depth b):ℕ):ℤ)∣W i-Z i)
    {f g : Slots (order b) → Sample}
    (u : ∀ i, Recorded A W E p b X (f i)) (v : ∀ i, Recorded A Z E p b Y (g i)) :
    Overlap (order b) f g := by
  let j : Slots (order b) := ⟨0,by omega⟩
  obtain ⟨z,mk,_⟩ := (u j).tag.lift
  obtain ⟨w,hw⟩ := reference ((u j).unitAt hp e) mk
  let L := Sum.elim f g
  have nonzero (d : Sample) (m : ¬(p:ℤ)∣d.x) : d.x≠0 :=
    fun l => m (by rw [l];exact dvd_zero _)
  have nz (i) : (L i).x≠0 := by
    cases i with
    | inl i => exact nonzero _ (u i).unit
    | inr i => exact nonzero _ (v i).unit
  have along (i) : Along ((X:ℤ)^(depth b)) (w*slope A W 2) (coeff A 0*w*W 0^2)
      (scaled (coeff A 0) (L i)) := by
    rw [←Nat.cast_pow]
    apply all_along hw
    cases i with
    | inl i => exact (u i).tag
    | inr i => exact (v i).tag.lower (pow_dvd_pow_of_dvd xy _) mod
  have small (i) : Small b X (scaled (coeff A 0) (L i)) := by
    cases i with
    | inl i => exact (u i).within r (Nat.le_mul_of_pos_right _ hp.pos)
    | inr i => exact (v i).within r y
  obtain ⟨R,s⟩ := interpolate pb r.fac c L nz along small
  exact ⟨R,fun i => s (.inl i),fun i => s (.inr i)⟩

#print axioms adjacent

end ThreeCubesResearch.Ladder
