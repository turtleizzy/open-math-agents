import Dec28PoleRoot
import Mathlib.Logic.Relation

/-! Successive slopes subject to the necessary order condition for a Laurent cubic identity. -/
namespace ThreeCubesResearch.Pole

/-- The leading order of one coefficient of index i meets a third of the target order. -/
def Hit (i j : ℤ) : Prop :=
  ∃ e W r s : ℤ, ¬(3:ℤ) ∣ e ∧ s ∣ i-j ∧ (e-3*W)*s = 3*i*r

/-- Arithmetic conditions after analyzing one edge and its reversal. -/
def Edge (i j : ℤ) : Prop :=
  -12 ≤ j ∧ j < i ∧ i ≤ 12 ∧
  (0 < i → 3 ∣ i → Hit i j) ∧ (j < 0 → 3 ∣ j → Hit (-j) (-i))

private theorem remove {a b : ℤ} (hn : ¬(3:ℤ) ∣ a) (h : 3 ∣ a*b) :
    3 ∣ b := (Int.prime_three.dvd_or_dvd h).resolve_left hn

theorem hit_bound {i j : ℤ} (h : Hit i j) (hi : 3 ∣ i)
    (lo : j < i) (small : i-j ≤ 24) : 9 ∣ i-j ∧ ¬(9:ℤ) ∣ i := by
  obtain ⟨e,W,r,s,he,step,eq⟩ := h
  have hn : ¬(3:ℤ) ∣ e-3*W := by omega
  have h₁ : 3 ∣ (e-3*W)*s := by rw [eq]; exact ⟨i*r,by ring⟩
  obtain ⟨k,hk⟩ := remove hn h₁
  rw [hk] at eq
  have e₁ : (e-3*W)*k = i*r := by
    have q : 3*((e-3*W)*k) = 3*(i*r) := by linear_combination eq
    omega
  have h₂ : 3 ∣ (e-3*W)*k := by rw [e₁]; exact dvd_mul_of_dvd_left hi r
  obtain ⟨b,hb⟩ := remove hn h₂
  refine ⟨dvd_trans (by omega : 9 ∣ s) step,?_⟩
  rintro ⟨z,hz⟩
  rw [hb,hz] at e₁
  have e₂ : (e-3*W)*b = 3*z*r := by
    have q : 3*((e-3*W)*b) = 3*(3*z*r) := by linear_combination e₁
    omega
  have h₃ : 3 ∣ (e-3*W)*b := by rw [e₂]; exact ⟨z*r,by ring⟩
  have hb₃ := remove hn h₃
  have big := dvd_trans (by omega : 27 ∣ s) step
  omega

def Side (m i : ℤ) : Prop :=
  (0 < i ∧ 9 ∣ m-i) ∨ (i ≤ 0 ∧ ¬(9:ℤ) ∣ m+i)

theorem side_step {i j m : ℤ} (edge : Edge i j) (hm : 3 ∣ m) (h : Side m i) :
    Side m j := by
  obtain ⟨low,lt,top,pos,neg⟩ := edge
  unfold Side at *
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · obtain ⟨_,_⟩ := hit_bound (pos a (by omega)) (by omega) lt (by omega)
    omega
  · by_contra no
    obtain ⟨_,_⟩ := hit_bound (neg (by omega) (by omega)) (by omega) (by omega) (by omega)
    omega

theorem no_chain {m : ℤ} (hm : 3 ∣ m) (hp : 0 < m)
    (path : Relation.TransGen Edge m (-m)) : False := by
  have prop {k : ℤ} (chain : Relation.TransGen Edge m k) : Side m k := by
    induction chain with
    | single a => exact side_step a hm (Or.inl ⟨hp,by simp⟩)
    | tail _ a ih => exact side_step a hm ih
  have h := prop path
  unfold Side at h
  omega

end ThreeCubesResearch.Pole
