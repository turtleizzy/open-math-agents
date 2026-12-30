import Dec30SCritNarrow

/-! Extract a short primitive direction and stop at its last supported modulus.
The distinct scales for the first and second observations leave room for charge transfer. -/
namespace ThreeCubesResearch.SCrit.Window
open Stride FX.Mesh DyadicCount RootBarrier SumOfThreeCubes Filter
open QC QC.Return QC.Band QC.Rim QC.Leap QC.Surge
variable {n K : ℤ} {T : ℕ → Vec} {S : Finset ℕ} {U V W X : Vec}
  {m p q a b c d h i j r s : ℕ}


def Always (T : ℕ → Vec) (S : Finset ℕ) (j : ℕ) :=
  ∀ b, j ≤ b → ∃ q V, Signal T S b q V

theorem last_large (narrow : Narrow T S a) (e : Laws n T S d) (s : Slow 1 3 T)
    (f : Active T S) (bad : Always T S d) (da : d ≤ a) :
    ∃ W r, Last n T S r (d+447*a^2) W ∧ 2^((100+100)*a^4) ≤ r := by
  have g := e.pos.trans_le da
  have l : d ≤ a^2 := da.trans (le_self_pow₀ g (by decide))
  have u : a^2 ≤ a^4 := pow_le_pow_right₀ g (by decide)
  obtain ⟨q,U,x⟩ := bad _ l
  obtain ⟨p,V,y⟩ := bad _ (l.trans u)
  have t := narrow q p U V ⟨_,le_rfl,u,x⟩ ⟨_,u,le_rfl,y⟩
  obtain ⟨q₀,hx,_⟩ := x.down e.row (by positivity)
  obtain ⟨p₀,hy,k⟩ := y.down e.row (by positivity)
  obtain ⟨W,r,w,z⟩ := terminal e s f hx hy t
  exact ⟨W,r,w,Rim.lower hy z ((Nat.pow_le_pow_right (by decide)
    (show (100+100)*a^4+447*a^4 ≤ 650*a^4 by omega)).trans k)⟩

theorem size_margin (big : 700000 ≤ a) (da : d ≤ a) :
    120000*(d+447*a^2) ≤ a^4 := by
  have h : d ≤ a^2 := da.trans (le_self_pow₀ (by omega) (by decide))
  have y : 700000^2*a^2 ≤ a^4 := by
    rw [show a^4=a^2*a^2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left big _)
  omega

theorem anchor (row : Row n T) (s : Slow 1 3 T) (no : ¬ IsSumOfThreeCubes n)
    (f : Active T S) (bad : Always T S j) :
    ∃ d b h r W, j ≤ b ∧ Leap.Frame n T S d b 100 h r W ∧ Start n T S 225 b := by
  obtain ⟨m,k⟩ := eventually_atTop.1 ((ready row s no f 100).and (starts row s no f 225))
  obtain ⟨d,l,e⟩ := laws row s no f (max 700000 (max m j))
  obtain ⟨a,da,u⟩ := narrow row s no f d
  have g : 700000 ≤ a := by omega
  obtain ⟨W,r,y,t⟩ := last_large u e s f (fun b v => bad b (by omega)) da
  have b0 : a ≤ a^4 := le_self_pow₀ (by omega) (by decide)
  obtain ⟨b,w,z,c⟩ := Leap.round (by omega) t
  obtain ⟨r0,g0⟩ := k b (by omega)
  exact ⟨d,b,d+447*a^2,r,W,by omega,
    ⟨r0,e,y,by decide,by omega,(size_margin g da).trans w,z,c⟩,g0⟩

theorem independent (e : Leap.Frame n T S d b 100 h r W) (x : Signal T S b q V) :
    cross (n • W) V ≠ 0 := by
  intro t
  have p := e.ready.pos
  obtain ⟨D,y,u⟩ := x.down e.laws.row p
  have low : 2^(203*b) ≤ r :=
    Rim.lower y (e.last.bound e.laws.row y t)
      ((Nat.pow_le_pow_right (by decide) (show 203*b+447*b ≤ 650*b by omega)).trans u)
  have k := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (low.trans e.high)
  omega

#print axioms last_large
#print axioms anchor
#print axioms independent

end ThreeCubesResearch.SCrit.Window
