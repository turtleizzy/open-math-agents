import Dec30HAGridMod

/-! An equal label with one color occurs on every transverse slice. The stretched coordinates make prescribed slices pairwise coprime. -/
namespace ThreeCubesResearch.HA

open Finset
open scoped Classical
set_option maxHeartbeats 1100000
noncomputable section

variable {m n i j k a b N : ℕ}

namespace Grid

variable {L : ℕ} {x y : Point} {p : Table}

theorem crossing_all {α : Type} (pos : 0 < N) (c : Point → ℕ) (v : Point → α)
    (h : ∀ x, Cell N n x → c x < n)
    (l : ∀ x y, Cell N n x → Cell N n y → c x = c y → Near n x y → v x = v y) :
    ∃ i < n, ∃ z : α, ∀ j < N, ∃ x, Cell N n x ∧ c x = i ∧ x i = j ∧ v x = z := by
  let missing (i : ℕ) (z : α) (j : ℕ) :=
    ¬∃ x, Cell N n x ∧ c x = i ∧ x i = j ∧ v x = z
  let tag (x : Point) (j : ℕ) := j < x (c x) ∧ missing (c x) (v x) j
  have mono (x y : Point) (hy : Cell N n y) (e : c x = c y)
      (f : v x = v y) (d : x (c x) ≤ y (c y)+1) (j) : tag x j → tag y j := by
    unfold tag
    rw [e,f]
    rw [e] at d
    rintro ⟨a,b⟩
    have t : y (c y) ≠ j := fun k => b ⟨y,hy,rfl,k,rfl⟩
    exact ⟨by omega,b⟩
  have edge (x y) (hx : Cell N n x) (hy : Cell N n y) (e : c x = c y) (s : Near n x y) :
      tag x = tag y := by
    have d := s (c x) (h x hx)
    have f := l x y hx hy e s
    funext j
    exact propext ⟨mono _ _ hy e f (by rw [←e];exact d.1) j,
      mono _ _ hx e.symm f.symm (by rw [←e];exact d.2) j⟩
  obtain ⟨i,u,x,y,_,hy,a,b,k,t,r⟩ := crossing pos c tag h edge
  refine ⟨i,u,v y,?_⟩
  intro j w
  by_contra no
  have m : tag y j := by
    unfold tag
    rw [b]
    have g : y i ≠ j := fun z => no ⟨y,hy,b,z,rfl⟩
    exact ⟨by omega,no⟩
  rw [←r] at m
  have m' := m.1
  rw [a,k] at m'
  omega

def stretch (m L : ℕ) (x : Point) : Point := fun j => min L (x (j%m) - (j/m)*L)

theorem stretch_at (s : i < m) (x : Point) (j L : ℕ) :
    stretch m L x (i+m*j) = min L (x i - j*L) := by
  unfold stretch
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt s,Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt s,zero_add]

theorem Near.stretch (s : Near m x y) (u : 0 < m) (k L : ℕ) :
    Near (m*k) (Grid.stretch m L x) (Grid.stretch m L y) := by
  intro j _
  have d := s _ (Nat.mod_lt j u)
  unfold Grid.stretch
  omega

def span (m k L : ℕ) (p : Table) (x y : Point) :=
  block (m*k) L p (stretch m L x) (stretch m L y)

theorem span_opposite (a : Primes (m*k) p) (b : Set.InjOn p ↑(corners (m*k)))
    (u : i < m) (r : j < N) (t : N ≤ k) (s : x i = j*L) (e : y i = N*L) :
    (span m k L p x x).Coprime (span m k L p y y) := by
  have d : i + m*j < m*k := by
    have w := Nat.mul_le_mul_left m (r.trans_le t : j+1 ≤ k)
    rw [Nat.mul_succ] at w
    omega
  apply a.opposite a d _ _ (fun _ c _ f z l => z (b c f l))
  · rw [stretch_at u,s];simp
  rw [stretch_at u,e]
  have w := Nat.mul_le_mul_right L (show j+1 ≤ N from r)
  rw [Nat.succ_mul] at w
  omega

#print axioms crossing_all
#print axioms span_opposite

end Grid

end
end ThreeCubesResearch.HA
