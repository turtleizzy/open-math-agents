import Dec30QCLocalLock

/-! Without a rational local point every tracked normal has a last depth. -/
namespace ThreeCubesResearch.QC

namespace Local
noncomputable section
open Stride FX.Mesh DyadicCount Return
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

open SumOfThreeCubes

structure Walk (n : ℤ) (T : ℕ → Vec) (p a : ℕ) (B : ℕ → Vec) : Prop where
  free : ¬ Rotor.RationalAt T p
  guard : ∀ j, a ≤ j → Guard n T p j
  short : ∀ j, a ≤ j → Thin T p j (B j)
  within : ¬ IsSumOfThreeCubes n ∨ ∃ L : Vec, L ≠ 0 ∧ ∀ j, a ≤ j → dot L (B j)=0

variable {B : ℕ → Vec}

theorem Walk.good (r : Walk n T p a B) : Guard n T p a := r.guard a le_rfl
theorem Walk.start (r : Walk n T p a B) : Thin T p a (B a) := r.short a le_rfl
theorem Walk.after (r : Walk n T p a B) (s : a ≤ i) : Walk n T p i B :=
  ⟨r.free,fun j h => r.guard j (s.trans h),fun j h => r.short j (s.trans h),
    r.within.imp_right fun ⟨L,l,m⟩ => ⟨L,l,fun j h => m j (s.trans h)⟩⟩

theorem Walk.up (r : Walk n T p a B) (s : a ≤ j) (e : j ≤ 10000000000*(a+1)) :
    Patch.Wave T a (p^j) (B j) := by
  apply to_wave (r.short _ s) r.good s
  have h := r.good.huge
  nlinarith


theorem Walk.flat (r : Walk n T p a B)
    (d : a ≤ i) (u : i ≤ 10000000000*(a+1))
    (e : a ≤ j) (v : j ≤ 10000000000*(a+1))
    (f : a ≤ k) (w : k ≤ 10000000000*(a+1)) :
    det (B i) (B j) (B k)=0 ∧
    Patch.center (B i) (B j) (B k) (dot (B i) (T (p^i))) (dot (B j) (T (p^j)))
      (dot (B k) (T (p^k)))=0 := by
  rcases r.good.window.rigid (r.up d u) (r.up e v) (r.up f w) with ⟨P,h,x,y,z⟩|b
  · rcases r.within with no | ⟨L,l,m⟩
    · exact (no ⟨P 0,P 1,P 2,h.symm⟩).elim
    have a0 := center_eval (B i) (B j) (B k) L
    rw [swap_dot _ L,swap_dot (B j) L,swap_dot (B k) L,m _ d,m _ e,m _ f] at a0
    have q : det (B i) (B j) (B k)=0 := by
      apply (smul_eq_zero.mp (show det (B i) (B j) (B k) • L=0 from ?_)).resolve_right l
      simpa [Patch.center] using a0.symm
    exact ⟨q,by rw [← x,← y,← z,center_eval,q,zero_smul]⟩
  exact b

#print axioms Walk.flat

theorem Walk.escape (r : Walk n T p a B) (c : Core T p a W) :
    ∃ i, ¬ Track p i W (atDepth T p i) := by
  by_contra! d
  have g := r.good
  apply r.free
  apply lock (h:=60*(4*a)) g.window.row g.prime
  intro j
  let i := 100*a+j+1
  have m := guide c g (by unfold i;omega : a ≤ i) (d i)
  have y := g.huge
  obtain ⟨A,D,t⟩ := m.raw (by omega) (by unfold i;omega)
  exact ⟨A,D,move g.window.row g.prime t (by unfold i;omega) (by unfold i;omega)⟩

#print axioms Walk.escape

structure Boundary (n : ℤ) (T : ℕ → Vec) (p a b : ℕ) (B : ℕ → Vec) (W : Vec) : Prop where
  run : Walk n T p a B
  deep : 1000000*a ≤ b
  core : Core T p a W
  direct : cross (B a) W=0
  last : Track p b W (atDepth T p b)
  lost : ¬ Track p (b+1) W (atDepth T p (b+1))

theorem last_track (r : Walk n T p a B) (c : Core T p a W)
    (x : cross (B a) W=0) (d : Track p (1000000*a) W (atDepth T p (1000000*a))) :
    ∃ b, Boundary n T p a b B W := by
  classical
  have g := r.good
  have e := r.escape c
  let b := Nat.find e
  have y : ¬ Track p b W (atDepth T p b) := Nat.find_spec e
  have l : 1000000*a < b := by
    by_contra! q
    exact y (d.transfer (deeper g.window.row g.prime q).symm q)
  refine ⟨b-1,r,by omega,c,x,?_,?_⟩
  · exact not_not.mp (Nat.find_min e (by change b-1 < b;omega))
  · rw [show b-1+1=b by omega]
    exact y


theorem Walk.boundary (r : Walk n T p a B)
    (h : cross (B a) (B (10000000000*a))=0) : ∃ b W, Boundary n T p a b B W := by
  obtain ⟨W,c,x⟩ := r.start.core
  have y := r.short (10000000000*a) (by omega)
  have k := y.follow r.good.window.row r.good.prime (along r.start.nz (flip_cross h) x)
    (by omega : 1000000*a ≤ 10000000000*a/3)
  obtain ⟨b,t⟩ := last_track r c x k
  exact ⟨b,W,t⟩

#print axioms Walk.boundary

end
end Local

end ThreeCubesResearch.QC
