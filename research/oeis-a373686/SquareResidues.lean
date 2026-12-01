import Mathlib

namespace A373686

/-- A square root of minus one lifts to every power of five. -/
lemma five_root (j : ℕ) : ∃ x : ℤ, (5:ℤ)^(j+1) ∣ x^2+1 := by
  induction j with
  | zero => exact ⟨2,1,by norm_num⟩
  | succ j ih =>
    obtain ⟨x,q,hq⟩ := ih
    use x*(1+3*(x^2+1)), q*(-1+(6+9*x^2)*5^j*q)
    calc
      _ = (x^2+1)*(-5+(6+9*x^2)*(x^2+1)) := by ring
      _ = _ := by rw [hq]; ring

/-- Every residue modulo a power of five is a sum of two squares. -/
lemma five_two_squares (j : ℕ) (n : ZMod (5^j)) : ∃ x y : ZMod (5^j), x^2+y^2=n := by
  cases j with
  | zero => change ∃ x y : ZMod 1, x^2+y^2=n; exact ⟨0,0,@Subsingleton.elim (ZMod 1) _ _ _⟩
  | succ j =>
    let m := 5^(j+1)
    obtain ⟨r,hr⟩ := five_root j
    have h0 : ((r^2+1 : ℤ) : ZMod m)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 (by simpa [m] using hr)
    push_cast at h0
    let u : ZMod m := ((m+1)/2 : ℕ)
    have hodd : Odd m := (by decide : Odd (5:ℕ)).pow
    have hu : 2*u=1 := by
      obtain ⟨s,hs⟩ := hodd
      have h2 : 2*((m+1)/2)=m+1 := by omega
      have hh := congrArg (fun k : ℕ => (k : ZMod m)) h2
      simpa [u,Nat.cast_mul,Nat.cast_add] using hh
    let i : ZMod m := r
    have hri : i^2 = -1 := by dsimp [i]; linear_combination h0
    change ∃ x y : ZMod m, x^2+y^2=n
    refine ⟨u*(n+1),i*u*(n-1),?_⟩
    calc
      _ = (u*(n+1))^2+i^2*(u*(n-1))^2 := by ring
      _ = (2*u)^2*n := by rw [hri]; ring
      _ = _ := by simp [hu]

def TwoSquares (m : ℕ) := ∀ n : ZMod m, ∃ x y : ZMod m, x^2+y^2=n

lemma twoSquares_mul {a b : ℕ} (hc : Nat.Coprime a b) (ha : TwoSquares a) (hb : TwoSquares b) :
    TwoSquares (a*b) := by
  intro n
  let E := ZMod.chineseRemainder hc
  obtain ⟨x,y,h⟩ := ha (E n).1
  obtain ⟨u,v,h'⟩ := hb (E n).2
  refine ⟨E.symm (x,u),E.symm (y,v),E.injective ?_⟩
  simpa only [map_add,map_pow,RingEquiv.apply_symm_apply,Prod.ext_iff,Prod.fst_add,Prod.snd_add,
    sq,map_mul,Prod.fst_mul,Prod.snd_mul] using And.intro h h'

lemma square_moduli (j : ℕ) (m : ℕ) (hm : m=30*5^j ∨ m=42*5^j ∨ m=78*5^j) : TwoSquares m := by
  rcases hm with rfl|rfl|rfl
  · rw [show 30*5^j=6*5^(j+1) by ring]
    exact twoSquares_mul ((by decide : Nat.Coprime 6 5).pow_right _) (by unfold TwoSquares; decide +kernel) (five_two_squares _)
  · exact twoSquares_mul ((by decide : Nat.Coprime 42 5).pow_right _) (by unfold TwoSquares; decide +kernel) (five_two_squares _)
  · exact twoSquares_mul ((by decide : Nat.Coprime 78 5).pow_right _) (by unfold TwoSquares; decide +kernel) (five_two_squares _)

lemma short_square {m : ℕ} [NeZero m] (x : ZMod m) :
    ∃ i : ℕ, 2*i ≤ m ∧ (i : ZMod m)^2=x^2 := by
  by_cases h : 2*x.val ≤ m
  · exact ⟨x.val,h,by simp⟩
  · refine ⟨(-x).val,?_,by simp⟩
    have hlt := ZMod.val_lt x
    rw [ZMod.neg_val]
    split <;> omega
end A373686
