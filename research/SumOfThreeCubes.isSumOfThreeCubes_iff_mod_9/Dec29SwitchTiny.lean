import Dec29SwitchSmall

/-! Ordinary one-variable approximation rules out very short lattice points. -/
namespace ThreeCubesResearch.Switch

open Stride RootBarrier Block

variable {n D : ℤ} {A W : Vec} {X E : ℕ} {K m j : ℤ}

theorem no_tiny (f : Avoid A W E X K) (kp : 1≤ K) (x : 0< X)
    (c : Contact n D A W (X^592510)) (nz : m≠0 ∨ j≠0)
    (l : |m|≤(X:ℤ)^67546) (u : |j|≤(X:ℤ)^67546) :
    ¬Lattice A W (X^592510) m j := by
  intro lat
  have xp : 0<(X:ℤ) := by positivity
  obtain ⟨z,h⟩ := mark c (by positivity) lat
  obtain ⟨a,d,p,b,_,s⟩ := reduced (by positivity : 0<(X:ℤ)^592510)
    (by positivity : 0<(X:ℤ)^296255) z
  let k := d*z-a*(X:ℤ)^592510
  have w : (X:ℤ)^592510∣k-d*z := ⟨-a,by unfold k;ring⟩
  have tt : (X:ℤ)^363801≤ K*(X:ℤ)^363801 :=
    le_mul_of_one_le_left (by positivity) kp
  have small (v : ℤ) (bnd : |v|≤(X:ℤ)^67546) : d*|v|≤ K*(X:ℤ)^363801 := by
    apply (mul_le_mul b bnd (abs_nonneg _) (by positivity)).trans
    rw [←pow_add]
    exact tt
  refine f nz h (u:=363801) (d:=0) (by decide) (by decide)
    (Nat.coprime_one_right E) (by simp) (by simp) p w (small _ l) (small _ u) ?_
  have bnd : |k|≤(X:ℤ)^296255 := by
    apply le_of_mul_le_mul_left _ (pow_pos xp 296255)
    rw [←pow_add]
    exact s
  exact bnd.trans ((pow_le_pow_right₀ (by omega) (by decide)).trans tt)

#print axioms no_tiny

end ThreeCubesResearch.Switch
