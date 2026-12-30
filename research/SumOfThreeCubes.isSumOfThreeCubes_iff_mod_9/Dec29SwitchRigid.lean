import Dec29SwitchExclude
import Dec29SwitchTiny

/-! Two incompatible restrictions on short directions, expressed with one fixed width. -/
namespace ThreeCubesResearch.Switch

open Stride RootBarrier

variable {n D : ℤ} {A W : Vec} {X E Y : ℕ} {K C L : ℤ}

structure Rigid (A W : Vec) (X : ℕ) (L : ℤ) : Prop where
  far : ∀ {m j : ℤ}, (m≠0 ∨ j≠0) → |m|≤(X:ℤ) → |j|≤(X:ℤ) →
    ¬Lattice A W (X^592510) m j
  line : ∀ {m j r s : ℤ}, Lattice A W (X^592510) m j → Lattice A W (X^592510) r s →
    |m|≤ L*(X:ℤ)^296255 → |j|≤ L*(X:ℤ)^296255 →
    |r|≤ L*(X:ℤ)^296255 → |s|≤ L*(X:ℤ)^296255 → m*s=j*r

theorem rigid (c : Contact n D A W (X^592510))
    (f : Avoid A W E X K) (t : Enough E K C) (e : 0< E) (x : E≤ X)
    (y : 1< Y) (q : X=Y^E) (lo : 6≤ X) (hi : count E≤ X) (h : (count E).factorial≤ X)
    (b : 2*L≤ K) (g : 2*L*(count E:ℤ)≤ C) : Rigid A W X L := by
  have xp := e.trans_le x
  have a : (X:ℤ)≤(X:ℤ)^67546 :=
    (pow_one (X:ℤ)).symm.le.trans (pow_le_pow_right₀ (by omega) (by decide))
  constructor
  · intro m j nz l u
    exact no_tiny f (by have := t.lo;omega) xp c nz (l.trans a) (u.trans a)
  · intro m j r s ma ra
    obtain ⟨S,mh⟩ := mark c (by positivity) ma
    obtain ⟨T,rh⟩ := mark c (by positivity) ra
    exact parallel_mark f t e x y q lo hi h b g mh rh

theorem constants (E : ℕ) (l : 1≤ L) :
    ∃ C K : ℤ, Enough E K C ∧ 2*L≤ K ∧ 2*L*(count E:ℤ)≤ C := by
  let C := 2*L*(count E:ℤ)+1
  have d : 1≤ C := le_add_of_nonneg_left (by positivity)
  let K := (1+2*(E:ℤ))*C+3+2*L
  have p : 0≤(1+2*(E:ℤ))*C := by positivity
  exact ⟨C,K,⟨d,by unfold K;omega,by unfold K;omega⟩,
    by unfold K;omega,by unfold C;omega⟩

#print axioms rigid
#print axioms constants

end ThreeCubesResearch.Switch
