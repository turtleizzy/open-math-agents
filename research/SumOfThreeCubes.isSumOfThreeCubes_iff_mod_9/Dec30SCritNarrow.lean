import Dec30SCritSignal

/-! Infinitely many strips have rank one even with uncontrolled extra
prime factors in each modulus. The charge is used only at the full modulus. -/
namespace ThreeCubesResearch.SCrit.Window
open Stride FX.Mesh DyadicCount RootBarrier SumOfThreeCubes Filter
open QC QC.Return QC.Band QC.Rim QC.Leap QC.Surge
variable {n K : ℤ} {T : ℕ → Vec} {S : Finset ℕ} {U V W X : Vec}
  {m p q a b c d h i j r s : ℕ}


def Entry (T : ℕ → Vec) (S : Finset ℕ) (a q : ℕ) (V : Vec) :=
  ∃ i, a^2 ≤ i ∧ i ≤ a^4 ∧ Signal T S i q V

def Narrow (T : ℕ → Vec) (S : Finset ℕ) (a : ℕ) :=
  ∀ q r U V, Entry T S a q U → Entry T S a r V → cross U V = 0

theorem Entry.wave (x : Entry T S b q V) (h : 670 ≤ a) (l : a ≤ b) (u : b ≤ a+1) :
    Patch.Wave T (a^2) q V := by
  obtain ⟨i,p,t,y⟩ := x
  have e := (Nat.pow_le_pow_left l 2).trans p
  have k : 670*i ≤ b^5 := by
    rw [pow_succ']
    exact Nat.mul_le_mul (h.trans l) t
  exact y.wave ((show a^2 ≤ 660*i by omega).trans_lt (Nat.lt_two_pow_self.trans_le y.low))
    (y.high.trans (Nat.pow_le_pow_right (by decide) (k.trans (adjacent (by omega) u))))
    (e.trans (le_self_pow₀ (by have := Nat.pow_le_pow_left h 2;omega) (by decide)))

theorem Entry.plane_bound (x : Entry T S a q V) (h : 0 < a) (row : Row n T)
    (k : 0 < K) (t : ∀ d z, Supported S d → (d:ℤ) ∣ z*polar W (T d) → (d:ℤ) ∣ z*K)
    (z : dot W V = 0) : a < K.natAbs := by
  obtain ⟨i,p,_,y⟩ := x
  have l := (le_self_pow₀ h (by decide : (2:ℕ) ≠ 0)).trans p
  obtain ⟨d,w,b⟩ := y.down row (h.trans_le l)
  obtain ⟨v,g,e⟩ := dot_mod w.line z
  have r := bound_mod w.nz k (t _ _ w.support g) e
  have f : (d:ℤ) ≤ K.natAbs*sz V := by rwa [Int.natAbs_of_nonneg k.le]
  have m : 2^(203*i) ≤ K.natAbs :=
    Rim.lower w f ((Nat.pow_le_pow_right (by decide) (show 203*i+447*i ≤ 650*i by omega)).trans b)
  exact (show a ≤ 203*i by omega).trans_lt (Nat.lt_two_pow_self.trans_le m)

theorem dense (x : ¬ Narrow T S a) :
    ∃ q r U V, Entry T S a q U ∧ Entry T S a r V ∧ cross U V ≠ 0 := by
  unfold Narrow at x
  push Not at x
  exact x

theorem trapped (g : 670 ≤ a) (l : ∀ b, a ≤ b → Patch.Flat T (b^2))
    (e : ∀ b, a ≤ b → ¬ Narrow T S b) :
    ∃ N : Vec, N ≠ 0 ∧ ∀ b, a ≤ b → ∀ q v, Entry T S b q v → dot N v=0 := by
  obtain ⟨q,r,U,V,x,y,z⟩ := dense (e a le_rfl)
  refine ⟨cross U V,z,?_⟩
  intro b h
  induction b, h using Nat.le_induction with
  | base =>
    intro m W w
    exact (l a le_rfl (x.wave g le_rfl (by omega)) (y.wave g le_rfl (by omega))
      (w.wave g le_rfl (by omega))).1
  | succ b h ih =>
    intro m W w
    obtain ⟨i,j,P,R,p,t,k⟩ := dense (e b h)
    have d := g.trans h
    exact in_span k (l b h (p.wave d le_rfl (by omega)) (t.wave d le_rfl (by omega))
      (w.wave d (by omega) le_rfl)).1 (ih _ _ p) (ih _ _ t)

theorem narrow (row : Row n T) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (f : Active T S) (j : ℕ) : ∃ a, j ≤ a ∧ Narrow T S a := by
  by_contra! bad
  have nc (z : ℤ) : z^3 ≠ n := fun e => no ⟨z,0,0,by simp [e]⟩
  obtain ⟨b,h⟩ := eventually_atTop.1 (Patch.rank row s no)
  let a := max 670 (max b j)
  have g : 670 ≤ a := le_max_left ..
  have p : max b j ≤ a := le_max_right ..
  have l (c : ℕ) (u : a ≤ c) : Patch.Flat T (c^2) :=
    h _ ((show b ≤ c by omega).trans (le_self_pow₀ (by omega) (by decide)))
  obtain ⟨N,z,t⟩ := trapped g l (fun c e => bad c (by omega))
  obtain ⟨K,k,w⟩ := plane_cap row s nc f z
  let m := max a K.natAbs
  have u : a ≤ m := le_max_left _ _
  obtain ⟨q,_,U,_,y,_,_⟩ := dense (bad m (by omega))
  exact (y.plane_bound (by omega) row k w (t _ u _ _ y)).not_ge (le_max_right _ _)

#print axioms Entry.wave
#print axioms Entry.plane_bound
#print axioms trapped
#print axioms narrow

end ThreeCubesResearch.SCrit.Window
