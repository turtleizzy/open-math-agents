import Dec30QCLeapPower

/-! Rounding the common dyadic scale up to a power of a selected prime costs at most one spare block. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

structure Scale (p a b k : ℕ) : Prop where
  hp : p.Prime
  pos : 0 < a
  le : a ≤ b
  low : 2^b ≤ p^a
  high : ∀ c : ℕ, c ≤ 2*k+1000 → p^(c*a) ≤ 2^((c+1)*b)

theorem scale (hp : p.Prime) (p0 : p ≤ 2^h) (pb : 0 < b)
    (l : (2*k+1000)*h ≤ b) : ∃ a, Scale p a b k := by
  have y : 2^b ≤ p^b := Nat.pow_le_pow_left hp.two_le _
  have z : ∃ a : ℕ, 2^b ≤ p^a := ⟨_,y⟩
  let a := Nat.find z
  have w : 2^b ≤ p^a := Nat.find_spec z
  have pa : 0 < a := by
    by_contra! d
    rw [show a=0 by omega,pow_zero] at w
    exact (one_lt_pow₀ (by decide : (1:ℕ) < 2) pb.ne').not_ge w
  have t : p^(a-1) < 2^b := lt_of_not_ge (Nat.find_min z (show a-1 < a by omega))
  have u : p^a ≤ 2^(b+h) := by
    rw [show p^a=p^(a-1)*p by rw [← pow_succ];congr 1;omega,pow_add]
    exact Nat.mul_le_mul t.le p0
  refine ⟨a,hp,pa,Nat.find_min' z y,w,?_⟩
  intro c f
  have e := (Nat.mul_le_mul_right h f).trans l
  rw [mul_comm c a,pow_mul]
  apply (Nat.pow_le_pow_left u _).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem Scale.into (e : Scale p a b k) (v : Fit 2 (c*b) x) : Fit p (c*a) x := by
  refine ⟨e.hp,v.le.trans ?_⟩
  have y := Nat.pow_le_pow_left e.low c
  rw [← pow_mul,← pow_mul,mul_comm b c,mul_comm a c] at y
  exact_mod_cast y

theorem Scale.embed (e : Scale p a b k) (v : Fit 2 h x) (l : h ≤ c*b) :
    Fit p (c*a) x := e.into (v.mono l)

theorem Scale.base (e : Scale p a b k) (v : Fit 2 h x) (l : h ≤ b) : Fit p a x :=
  ⟨e.hp,v.le.trans (by exact_mod_cast (Nat.pow_le_pow_right (by decide) l).trans e.low)⟩

#print axioms scale
#print axioms Scale.into
#print axioms Scale.embed
#print axioms Scale.base
end
end Leap

end ThreeCubesResearch.QC
