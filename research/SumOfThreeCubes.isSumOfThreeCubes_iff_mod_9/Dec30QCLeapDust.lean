import Dec30QCLeapAxis

/-! The square-root construction is short enough from six times the exponent of the annihilator. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

set_option exponentiation.threshold 710000 in
theorem Axis.short (e : Axis n T p b a I r q W V) (l : start I a ≤ j)
    (k : d ≤ max b (limit I a)) (m : Box p (size I a j) v) :
    (d:ℤ)^700000*sz v^3 ≤ ((p:ℤ)^j)^2 := by
  have g := e.pos
  have y := e.prime.pos
  have z := sz_nonneg v
  have x : (d:ℤ) ≤ (↑(max b (limit I a)):ℤ) := by exact_mod_cast k
  have t := (pow_le_pow_left₀ (by positivity) x 700000).trans e.log
  apply (mul_le_mul t (pow_le_pow_left₀ z m.size 3) (by positivity) (by positivity)).trans
  rw [← pow_mul,← pow_add,← pow_mul]
  unfold size
  unfold start at l
  exact pow_le_pow_right₀ (by exact_mod_cast e.prime.one_lt.le) (by omega)

theorem Axis.dust (e : Axis n T p b a I r q W V) (l : start I a ≤ j)
    (k : j ≤ limit I a) : ∃ v, Dust T p b a I j v := by
  obtain ⟨i,d⟩ := exists_coord e.pair
  obtain ⟨U,y,t,f,g⟩ := Local.short_partner e.prime j i (atDepth T p j)
  have v := (Local.cross_track (e.relation k) g).parallel (Return.level e.row e.prime j)
  have nz := smul_ne_zero (e.guard a le_rfl).nn (Local.axis_change i d t y)
  have m := ((((e.first.cross e.second).cross f).scale e.level).mono
    (show a+(a+I+1+((j+1)/2+1)+1) ≤ size I a j by have := e.pos;unfold size;omega))
  have w : a ≤ j := by unfold start at l;omega
  have p := e.pos
  refine ⟨_,l,k,m,⟨by omega,nz,v,e.short l (k.trans (le_max_right ..)) m⟩,?_,?_,v,?_⟩
  · exact e.big.trans_le (Nat.pow_le_pow_right e.prime.pos w)
  · exact (Nat.pow_le_pow_right e.prime.pos k).trans e.cap
  rw [Nat.cast_pow]
  exact e.short l (le_max_left ..) m

#print axioms Axis.short
#print axioms Axis.dust
end
end Leap

end ThreeCubesResearch.QC
