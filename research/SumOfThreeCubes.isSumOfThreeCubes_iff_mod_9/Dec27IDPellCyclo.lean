import Mathlib

/-! Affine action on the roots of a binomial of degree divisible by nine.
An invariant labelling agrees with the third-turn translate on at least
two entries in every group of three consecutive entries. -/
namespace ThreeCubesResearch.ID.PellSparse

open Function
variable {Y : Type*} {c : ℤ → Y} {b h : ℤ}

private theorem shift {u v k : ℤ} (hp : Periodic c k) (hd : k ∣ u-v) :
    c u=c v := by
  obtain ⟨l,hl⟩ := hd
  have ht := hp.zsmul l v
  rw [zsmul_eq_mul,Int.cast_id,mul_comm l k,←hl] at ht
  simpa using ht

private theorem period_step (hh : 3∣h) (hp : Periodic c (3*h))
    (hg : ∀ i, c (i+h*i+b)=c i) :
    Periodic c (3*b) := by
  intro i
  let g := fun x : ℤ => x+h*x+b
  have ht : c (g (g (g i)))=c i :=
    (hg (g (g i))).trans ((hg (g i)).trans (hg i))
  refine Eq.trans (shift hp ?_) ht
  obtain ⟨p,hp'⟩ := hh
  refine ⟨-((1+h+p*h)*i+b+p*b),?_⟩
  dsimp [g]
  rw [hp']
  ring

private theorem good {B H d i : ℤ} (hh : 3∣h)
    (hd : h=d*H) (hb : b=d*B) (hp : Periodic c (3*d))
    (hg : ∀ i, c (i+h*i+b)=c i)
    (hx : c (i+h)≠c i) : ¬3∣H ∧ 3∣H*i+B := by
  constructor
  · rintro ⟨p,hp'⟩
    apply hx
    apply shift hp
    exact ⟨p,by rw [hd,hp']; ring⟩
  · by_contra hv
    apply hx
    have hc : 3∣H-(H*i+B) ∨ 3∣H-2*(H*i+B) ∨ 3∣H := by
      have h1 : H%3=0 ∨ H%3=1 ∨ H%3=2 := by omega
      have h2 : (H*i+B)%3=1 ∨ (H*i+B)%3=2 := by omega
      rcases h1 with h1|h1|h1 <;> rcases h2 with h2|h2 <;> omega
    rcases hc with ⟨p,hp'⟩|⟨p,hp'⟩|⟨p,hp'⟩
    · refine Eq.trans (shift hp ?_) (hg i)
      exact ⟨p,by rw [hd,hb]; linear_combination d*hp'⟩
    · refine Eq.trans (shift hp ?_) ((hg (i+h*i+b)).trans (hg i))
      obtain ⟨q,hq⟩ := hh
      refine ⟨p-q*(H*i+B),?_⟩
      rw [hd,hb]
      rw [hd] at hq
      linear_combination d*hp' - d*(H*i+B)*hq
    · apply shift hp
      exact ⟨p,by rw [hd,hp']; ring⟩

theorem two_good (hh : 3∣h) (hp : Periodic c (3*h))
    (hg : ∀ i, c (i+h*i+b)=c i) (i : ℤ) :
    let ok := fun j : ℤ => c (j+h)=c j
    ok i ∧ ok (i+1) ∨ ok i ∧ ok (i+2) ∨ ok (i+1) ∧ ok (i+2) := by
  let d : ℤ := Int.gcd h b
  obtain ⟨H,hd⟩ : d∣h := Int.gcd_dvd_left h b
  obtain ⟨B,hb⟩ : d∣b := Int.gcd_dvd_right h b
  have he : Periodic c (3*d) := by
    have hv := period_step hh hp hg
    have hw := (hp.zsmul (Int.gcdA h b)).add_period (hv.zsmul (Int.gcdB h b))
    simp only [zsmul_eq_mul,Int.cast_id] at hw
    unfold d
    rw [Int.gcd_eq_gcd_ab]
    convert hw using 1
    · rfl
    · ring
  have h0 := good (i:=i) hh hd hb he hg
  have h1 := good (i:=i+1) hh hd hb he hg
  have h2 := good (i:=i+2) hh hd hb he hg
  rw [mul_add, mul_one] at h1
  rw [mul_add] at h2
  dsimp only
  by_cases a : c (i+h)=c i
  · by_cases a1 : c (i+1+h)=c (i+1)
    · exact Or.inl ⟨a,a1⟩
    · refine Or.inr (Or.inl ⟨a,?_⟩)
      by_contra a2
      have := h1 a1
      have := h2 a2
      omega
  · refine Or.inr (Or.inr ⟨?_,?_⟩)
    · by_contra a1
      have := h0 a
      have := h1 a1
      omega
    · by_contra a2
      have := h0 a
      have := h2 a2
      omega

#print axioms two_good
end ThreeCubesResearch.ID.PellSparse
