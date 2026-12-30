import Dec30HAGridSlice

/-! A monochromatic label recurs at as many pairwise coprime moduli as prescribed. All touching pairs still have a common divisor at the same scale. -/
namespace ThreeCubesResearch.HA.Grid

open Finset
open scoped Classical
set_option maxHeartbeats 1100000
noncomputable section

variable {m n i j k a b N : ℕ}

variable {L : ℕ} {x y : Point} {p : Table} {M : ℕ}

structure Frame (M m k : ℕ) (p : Table) : Prop where
  pos : 0 < m
  pr : Primes (m*k) p
  inj : Set.InjOn p ↑(corners (m*k))
  avoid : ∀ s ∈ corners (m*k), M.Coprime (p s)

theorem frame (M : ℕ) (a : 0 < M) (b : 0 < m) (k : ℕ) : ∃ p, Frame M m k p := by
  let t := Nat.nth Nat.Prime
  have u : StrictMono t := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have v (i) : (t i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  let p : Table := fun s => t (M+1+Encodable.encode s)
  refine ⟨p,b,fun _ _ => v _,?_,?_⟩
  · intro s _ r _ e
    exact Encodable.encode_injective (Nat.add_left_cancel (u.injective e))
  intro s _
  apply Nat.Coprime.symm
  apply (v _).coprime_iff_not_dvd.mpr
  intro d
  have l : M+1+Encodable.encode s ≤ t (M+1+Encodable.encode s) := u.id_le _
  have w := Nat.le_of_dvd a d
  omega

variable (h : Frame M m k p)
include h

theorem Frame.coprime (L) (x y : Point) : M.Coprime (span m k L p x y) := by
  unfold span block
  apply Nat.Coprime.prod_right
  intro s u
  exact (h.avoid s u).pow_right _

theorem Frame.lower (L) (s : Near m x y) :
    2^L ≤ overhead (m*k) p * span m k L p x y :=
  h.pr.lower (s.stretch h.pos k L)

theorem Frame.collect {α : Type} (L) (c : Point → ℕ) (v : Point → α)
    (small : ∀ x, Cell (k*L+1) m x → c x < m)
    (edge : ∀ x y, Cell (k*L+1) m x → Cell (k*L+1) m y → c x = c y →
      Near m x y → v x = v y) :
    ∃ i < m, ∃ (z : α) (w : ℕ → Point),
      (∀ j ≤ k, Cell (k*L+1) m (w j) ∧ c (w j) = i ∧ v (w j) = z) ∧
      ∀ a ≤ k, ∀ b ≤ k, a ≠ b →
        (span m k L p (w a) (w a)).Coprime (span m k L p (w b) (w b)) := by
  obtain ⟨i,r,z,t⟩ := crossing_all (Nat.succ_pos (k*L)) c v small edge
  choose! w h1 h2 h3 h4 using fun j (l : j ≤ k) =>
    t (j*L) (Nat.lt_succ_of_le (Nat.mul_le_mul_right L l))
  refine ⟨i,r,z,w,fun j u => ⟨h1 j u,h2 j u,h4 j u⟩,?_⟩
  intro a u b s e
  rcases lt_or_gt_of_ne e with l|l
  · exact span_opposite h.pr h.inj r l s (h3 a u) (h3 b s)
  exact (span_opposite h.pr h.inj r l u (h3 b s) (h3 a u)).symm

#print axioms frame
#print axioms Frame.collect

end
end ThreeCubesResearch.HA.Grid
