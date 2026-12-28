import Dec29FiniteStep

/-! Propagating the two possible affine constraints along a row of coherent approximations. -/
namespace ThreeCubesResearch.FiniteLift

variable {p u a v : Tri} {B m M n : ℤ}

theorem trivial_reach (B m : ℤ) (p u : Tri) : Reached B m p u u := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro v _
  unfold Along
  ext <;> simp [cross,diff,O]

theorem next_reach (r : Reached B m p u a) (h : Short B m p (sc 3 v)) :
    Reached B m p u (inc a M v) := by
  constructor
  · intro w k
    have z := k _ h
    have g := r.1 w k
    simp only [dot,sc,inc] at z g ⊢
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination 3*g+M*z
  · intro w k
    have z := k _ h
    have g := r.2 w k
    unfold Along at g ⊢
    ext
    · have q := congrArg Tri.x z
      have b := congrArg Tri.x g
      simp only [cross,sc,inc,diff,O] at q b ⊢
      apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
      linear_combination 3*b+M*q
    · have q := congrArg Tri.y z
      have b := congrArg Tri.y g
      simp only [cross,sc,inc,diff,O] at q b ⊢
      apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
      linear_combination 3*b+M*q
    · have q := congrArg Tri.z z
      have b := congrArg Tri.z g
      simp only [cross,sc,inc,diff,O] at q b ⊢
      apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
      linear_combination 3*b+M*q

structure Row (B n : ℤ) (a r L : ℕ) (T : ℕ → Tri) : Prop where
  target : Small B 1 n
  pos : 1  ≤  a
  size : ∀ j, r ≤ j → j ≤ L → Box B j (T j)
  near : ∀ i j, r ≤ i → i ≤ j → j ≤ L → Near (B^i) (T i) (T j)
  fits : ∀ j k, r ≤ j → j ≤ L → k*a ≤ j → B^(j+k) ∣ F (T j)-n

namespace Row

variable {a r L i j k : ℕ} {T : ℕ → Tri}

theorem one (e : Row B n a r L T) (b : r ≤ i) (c : i < L) (d : k*a ≤ i) :
    ∃ v, T (i+1) = inc (T i) (B^i) v ∧ Short B (B^k) (T L) (sc 3 v) := by
  obtain ⟨v,h⟩ := get_step (e.near i (i+1) b (by omega) c)
  have t := e.pos
  have g := e.size (i+1) (by omega) c
  have l := e.fits (i+1) k (by omega) c (by omega)
  rw [h] at g l
  have f : k ≤ i := (Nat.le_mul_of_pos_right k t).trans d
  exact ⟨v,h,short_step (e.size i b c.le) g f (e.fits i k b c.le d) l
    (e.near i L b c.le le_rfl)⟩

theorem reach (e : Row B n a r L T) (b : r ≤ i) (c : i ≤ j) (l : j ≤ L)
    (d : k*a ≤ i) : Reached B (B^k) (T L) (T i) (T j) := by
  induction j, c using Nat.le_induction with
  | base => exact trivial_reach _ _ _ _
  | succ j cj ih =>
    obtain ⟨v,h,t⟩ := e.one (b.trans cj) l (d.trans cj)
    rw [h]
    exact next_reach (ih (by omega)) t

theorem stationary (e : Row B n a r L T) (b : r ≤ i) (c : i ≤ j) (l : j ≤ L)
    (d : k*a ≤ i) (h : ∀ v, Short B (B^k) (T L) v → v=O) : T j=T i := by
  induction j, c using Nat.le_induction with
  | base => rfl
  | succ j cj ih =>
    obtain ⟨v,q,t⟩ := e.one (b.trans cj) l (d.trans cj)
    rw [q,ih (by omega)]
    have z := h _ t
    have x := congrArg Tri.x z
    have y := congrArg Tri.y z
    have w := congrArg Tri.z z
    simp only [sc,O] at x y w
    have vx : v.x=0 := by omega
    have vy : v.y=0 := by omega
    have vz : v.z=0 := by omega
    ext <;> simp [inc,vx,vy,vz]

end Row

#print axioms Row.reach
#print axioms Row.stationary

end ThreeCubesResearch.FiniteLift
