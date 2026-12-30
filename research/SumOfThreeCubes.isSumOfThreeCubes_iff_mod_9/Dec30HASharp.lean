import Dec30HARich
import Dec30HAGridSharp

/-! Exact sharpness on every large multiplicative interval, for some m fixed rows at each admissible nonzero target. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Grid LC
variable {L : ℕ} {x y : Point} {X Y V W : Vec} {p : ℕ → Table}

variable {f : ℕ → Anchor n}

theorem Rich.table (h : Rich D (2^m)) : ∃ p : Table, Primes m p ∧
    (∀ s ∈ corners m,p s ∣ D.natAbs) ∧ Set.InjOn p ↑(corners m) := by
  obtain ⟨S,a,u⟩ := h
  have v : Fintype.card (corners m) = Fintype.card S := by
    rw [Fintype.card_coe,Fintype.card_coe,corners,card_powerset,card_range,a]
  let e := Fintype.equivOfCardEq v
  let p (s : Finset ℕ) := if t : s ∈ corners m then (e ⟨s,t⟩).val else 0
  have b (s) (t : s ∈ corners m) : p s ∈ S := by
    simp only [p,dif_pos t]
    exact (e ⟨s,t⟩).property
  refine ⟨p,fun s t => (u _ (b s t)).1,fun s t => (u _ (b s t)).2,?_⟩
  intro s x r y c
  change s ∈ corners m at x
  change r ∈ corners m at y
  simp only [p,dif_pos x,dif_pos y] at c
  exact congrArg Subtype.val (e.injective (Subtype.ext c))

theorem rich_grid (nz : n ≠ 0) (ok : ¬ (n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (m : ℕ) :
    ∃ (f : ℕ → Anchor n) (p : ℕ → Table), PoleGrid m f p := by
  obtain ⟨f,h,s⟩ := rich_series nz ok 1 Nat.one_pos (fun _ => 2^m) (fun _ => Nat.two_pow_pos m)
  choose p u v a using fun i => (s i).2.table
  exact ⟨f,p,h,fun i _ => u i,fun i _ => v i,fun i _ => a i⟩

theorem sharp_rows (nz : n ≠ 0) (ok : ¬ (n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (d : 2 ≤ m) :
    ∃ (R : ℕ → ℕ → Vec) (C E : ℤ) (H L : ℕ),
      (∀ i, Row n (R i)) ∧ 0 < C ∧ 0 < E ∧
      (∀ q : ℕ, 0 < q → ∃ i < m, sz (R i q)^(2*m) ≤ C^(2*m)*(q:ℤ)^(2*m+1)) ∧
      (∀ r : ℕ, L ≤ r → ∃ q : ℕ, r ≤ q ∧ q ≤ H*r ∧ ∀ i < m, ∀ X,
        Hit n (R i) q X → (q:ℤ)^(2*m+1) ≤ E*sz X^(2*m)) := by
  obtain ⟨f,p,h⟩ := rich_grid nz ok m
  have u : Guarantee n (fun i => (f i).points) := by
    refine ⟨fun i => (f i).row,?_⟩
    intro I
    exact ⟨cap f I,cap_pos f I,fun _ _ _ _ _ a b c d => h.sep.hit a b c d⟩
  obtain ⟨C,c,l⟩ := u.pointwise m (by omega)
  obtain ⟨E,e,L,k⟩ := h.sharp d
  exact ⟨_,C,E,_,L,u.row,c,e,l,k⟩

#print axioms rich_grid
#print axioms sharp_rows

end
end ThreeCubesResearch.HA
