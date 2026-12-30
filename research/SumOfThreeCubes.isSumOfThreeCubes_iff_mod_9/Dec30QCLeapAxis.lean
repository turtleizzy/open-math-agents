import Dec30QCLeapConflict

/-! A deep relation at one prime supplies a family of observations in the prescribed two-dimensional plane. -/
namespace ThreeCubesResearch.QC

namespace Leap
noncomputable section
open Stride FX.Mesh DyadicCount Return RootBarrier SumOfThreeCubes Filter Band Rim
variable {δ : ℤ} {X Y : Vec} {G Z I : ℕ} {S : Finset ℕ} {C L : ℤ} {B : Vec}
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

def start (I a : ℕ) := 6*I+40*a
def limit (I a : ℕ) := 10000000000*(I+100*a)
def depth (I a : ℕ) := 2*I+50*a
def size (I a j : ℕ) := I+3*a+(j+1)/2+2

structure Axis (n : ℤ) (T : ℕ → Vec) (p b a I r q : ℕ) (W V : Vec) : Prop where
  pos : 0 < a
  prime : p.Prime
  guard : ∀ j, a ≤ j → Local.Guard n T p j
  big : b < p^a
  log : ((max b (limit I a):ℕ):ℤ)^700000 ≤ (p:ℤ)^a
  cap : p^(limit I a) ≤ 2^(b^3)
  left : Patch.Wave T b r W
  right : Patch.Wave T b q V
  flat : Patch.Flat T b
  pair : cross W V ≠ 0
  first : Box p a W
  second : Box p I V
  level : Fit p a n
  t : Fit p a (dot W (T r))
  w : Fit p (4*I+4*a) (dot V (T q))
  congr : dot W (atDepth T p (depth I a)) ≡ dot W (T r) [ZMOD (p:ℤ)^(depth I a)]
  ann : (p:ℤ)^(limit I a) ∣ polar (cross W V) (atDepth T p (limit I a))
  apart : ∀ j v, start I a ≤ j → j ≤ limit I a → Thin T p j v → cross W v ≠ 0

structure Dust (T : ℕ → Vec) (p b a I j : ℕ) (v : Vec) : Prop where
  low : start I a ≤ j
  high : j ≤ limit I a
  small : Box p (size I a j) v
  thin : Thin T p j v
  wave : Patch.Wave T b (p^j) v

theorem Axis.row (e : Axis n T p b a I r q W V) : Row n T :=
  (e.guard a le_rfl).window.row

theorem Axis.nc (e : Axis n T p b a I r q W V) : ∀ z : ℤ, z^3 ≠ n :=
  (e.guard a le_rfl).window.nc

theorem Dust.low' (d : Dust T p b a I j v) : a ≤ j := by
  have := d.low
  unfold start at *
  omega

theorem Axis.relation (e : Axis n T p b a I r q W V) (l : j ≤ limit I a) :
    (p:ℤ)^j ∣ polar (cross W V) (atDepth T p j) := by
  have d := (deeper e.row e.prime l).polar (cross W V)
  exact (dvd_sub_right ((pow_dvd_pow _ l).trans e.ann)).mp d.symm.dvd

#print axioms Axis.relation
end
end Leap

end ThreeCubesResearch.QC
