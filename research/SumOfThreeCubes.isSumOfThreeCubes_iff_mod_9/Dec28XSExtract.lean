import Dec28XSSparse

/-! The large summands in a competing sum take a bounded number of values. -/
namespace ThreeCubesResearch.XS.Sparse

open Finset

variable {ι : Type*} {S : Set ℕ} {C D r h R s : ℕ} {l : List ℕ} {b : ℤ}

def Close (l : List ℕ) (b : ℤ) (s D : ℕ) : Prop :=
  -(D:ℤ) ≤ l.sum+b-(s:ℤ) ∧ l.sum+b-(s:ℤ) ≤ D

def Far (h : ℕ) (b : ℤ) : Prop := (h:ℤ) ≤ 2*((h:ℤ)-b).natAbs

def Recurs (S : Set ℕ) (c : ℕ → ι) : Prop := ∀ i M, ∃ h ∈ S, M<h ∧ c h=i

theorem pick {c : ℕ → ι} (hc : Recurs S c) (i : ι) (M K : ℕ) :
    ∃ T, ∀ B : Finset ℤ, B.card ≤ K → ∃ h ∈ S,
      M<h ∧ h≤T ∧ c h=i ∧ ∀ b∈B, Far h b := by
  induction K with
  | zero =>
    obtain ⟨h,sh,p,w⟩ := hc i M
    refine ⟨h,?_⟩
    intro B hb
    have : B=∅ := card_eq_zero.mp (by omega)
    exact ⟨h,sh,p,le_rfl,w,by simp [this]⟩
  | succ K ih =>
    obtain ⟨T,ht⟩ := ih
    obtain ⟨h,sh,p,w⟩ := hc i (M+4*T)
    refine ⟨h,?_⟩
    intro B hb
    by_cases e : ∀ b∈B, Far h b
    · exact ⟨h,sh,by omega,le_rfl,w,e⟩
    push Not at e
    obtain ⟨b,hb',bad⟩ := e
    obtain ⟨a,sa,ma,at',ca,ok⟩ := ht (B.erase b)
      (by rw [card_erase_of_mem hb']; omega)
    refine ⟨a,sa,ma,by omega,ca,?_⟩
    intro t tm
    by_cases d : t=b
    · subst t
      unfold Far at bad ⊢
      omega
    · exact ok t (mem_erase.mpr ⟨d,tm⟩)

theorem single (ol : Over S l) (len : l.length ≤ r)
    (fh : Far h b) (big : 4*(s+D)<h) (close : Close l b (h+s) D) :
    ∃ x ∈ l, x ∈ bin S (2*r) ((h:ℤ)-b).natAbs := by
  unfold Far at fh
  unfold Close at close
  have p : 0<l.sum := by omega
  have q : ((h:ℤ)-b).natAbs ≤ 2*l.sum := by omega
  obtain ⟨x,hx,le⟩ := some_large p len q
  have := sum_ge hx
  exact ⟨x,hx,in_bin.mpr ⟨ol x hx,by omega,le⟩⟩

theorem double (g : Gap S C) (sh : h ∈ S) (ol : Over S l) (len : l.length ≤ r)
    (big : 4*C*(s+D)<h) (close : Close l 0 (h+s) D) (miss : h∉l) :
    ∃ x ∈ l, ∃ y ∈ l.erase x, x ∈ bin S (2*C*r) h ∧ y ∈ bin S (2*C*r) h := by
  unfold Close at close
  have small : s+D<h := by nlinarith [g.pos]
  have p : 0<l.sum := by omega
  have q : h ≤ 2*C*l.sum := by nlinarith [g.pos,show h ≤ l.sum+D by omega]
  obtain ⟨x,hx,le⟩ := some_large p len q
  have xu := sum_ge hx
  have xl : x<h := by
    by_contra! u
    have v : h<x := lt_of_le_of_ne u (by intro e; exact miss (e.symm ▸ hx))
    have gap := g.wide h sh x (ol x hx) v
    have hh := Nat.mul_le_mul_left C (show x≤h+(s+D) by omega)
    nlinarith
  have gap := g.wide x (ol x hx) h sh xl
  have split := sum_split hx
  have q' : h ≤ 2*C*(l.erase x).sum := by
    have hh := Nat.mul_le_mul_left C (show h≤x+(l.erase x).sum+D by omega)
    nlinarith
  have p' : 0<(l.erase x).sum := by
    by_contra! z
    rw [show (l.erase x).sum=0 by omega,mul_zero] at q'
    omega
  obtain ⟨y,hy,le'⟩ := some_large p'
    (show (l.erase x).length≤r by rw [List.length_erase_of_mem hx]; omega) q'
  have yu := sum_ge hy
  exact ⟨x,hx,y,hy,in_bin.mpr ⟨ol x hx,by omega,le⟩,
    in_bin.mpr ⟨ol.remove x y hy,by omega,le'⟩⟩

#print axioms pick
#print axioms double
end ThreeCubesResearch.XS.Sparse
