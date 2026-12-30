import Dec30QCSurgeProjected

/-! Using the primitive projection starts the prime run with a second coefficient twice as large. -/
namespace ThreeCubesResearch.QC

namespace Surge
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim Leap
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

structure Route (n : ℤ) (T : ℕ → Vec) (p b a I r q : ℕ) (W V : Vec) : Prop where
  big : 3 ≤ a
  prime : p.Prime
  guard : ∀ j, a ≤ j → Local.Guard n T p j
  low : b < p^a
  allowance : ((max b (limit I a):ℕ):ℤ)^700000 ≤ (p:ℤ)^a
  cap : p^(limit I a) ≤ 2^(b^3)
  left : Patch.Wave T b r W
  right : Patch.Wave T b q V
  flat : Patch.Flat T b
  pair : cross W V ≠ 0
  first : Box p a W
  second : Box p (2*I) V
  level : Fit p a n
  t : Fit p a (dot W (T r))
  w : Fit p (8*I+4*a) (dot V (T q))
  congr : dot W (atDepth T p (depth I a)) ≡ dot W (T r) [ZMOD (p:ℤ)^(depth I a)]
  ann : (p:ℤ)^(2*limit I a) ∣ polar (cross W V) (atDepth T p (2*limit I a))
  apart : ∀ j v, start I a ≤ j → j ≤ limit I a → Thin T p j v → cross W v ≠ 0

theorem Route.pos (e : Route n T p b a I r q W V) : 0 < a := by have := e.big;omega
theorem Route.row (e : Route n T p b a I r q W V) : Row n T := (e.guard a le_rfl).window.row

set_option exponentiation.threshold 710000 in
theorem Route.short (e : Route n T p b a I r q W V) (l : start I a ≤ j)
    (k : d ≤ max b (limit I a)) (m : Box p (size I a j) v) :
    (d:ℤ)^700000*sz v^3 ≤ ((p:ℤ)^j)^2 := by
  have g := e.pos
  have z := sz_nonneg v
  have x : (d:ℤ) ≤ (↑(max b (limit I a)):ℤ) := by exact_mod_cast k
  have t := (pow_le_pow_left₀ (by positivity) x 700000).trans e.allowance
  apply (mul_le_mul t (pow_le_pow_left₀ z m.size 3) (by positivity) (by positivity)).trans
  rw [← pow_mul,← pow_add,← pow_mul]
  unfold size
  unfold start at l
  exact pow_le_pow_right₀ (by exact_mod_cast e.prime.one_lt.le) (by omega)

theorem Route.dust (e : Route n T p b a I r q W V) (l : start I a ≤ j)
    (k : j ≤ limit I a) : ∃ v, Dust T p b a I j v := by
  have x := e.big
  have g : 3*(a+2*I+1) ≤ j := by unfold start at l;omega
  have u : j+(a+2*I+1) ≤ 2*limit I a := by unfold limit at *;omega
  have d := (pow_dvd_pow (p:ℤ) u).trans e.ann
  obtain ⟨Z,y,t,h⟩ := project e.prime (e.first.cross e.second) e.pair g d
  have f := t.transfer (deeper e.row e.prime (by omega : j ≤ 2*limit I a)).symm le_rfl
  have v := f.parallel (Return.level e.row e.prime j)
  have nz := smul_ne_zero (e.guard a le_rfl).nn y
  have m := (h.scale e.level).mono (show a+((j+(a+2*I+1)+1)/2+4) ≤ size I a j by unfold size;omega)
  have w : a ≤ j := by unfold start at l;omega
  refine ⟨_,l,k,m,⟨by omega,nz,v,e.short l (k.trans (le_max_right ..)) m⟩,?_,?_,v,?_⟩
  · exact e.low.trans_le (Nat.pow_le_pow_right e.prime.pos w)
  · exact (Nat.pow_le_pow_right e.prime.pos k).trans e.cap
  rw [Nat.cast_pow]
  exact e.short l (le_max_left ..) m

#print axioms Route.short
#print axioms Route.dust
end
end Surge

end ThreeCubesResearch.QC
