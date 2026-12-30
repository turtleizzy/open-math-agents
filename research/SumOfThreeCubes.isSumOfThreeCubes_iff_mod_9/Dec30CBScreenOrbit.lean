import Dec30CBScreenThree

/-! Finite reflection orbits recover the local cubes on the integral conic. -/

noncomputable section
namespace ThreeCubesResearch.Bridge.Reflect.Screen

open NX.Toric Turn
open scoped Classical

set_option maxHeartbeats 2500000

section Period

open Function

def turn {R : Type} [CommRing R] (n k : R) (p : R×R) : R×R :=
  (2*n-p.2+(k^3-2)*p.1,p.1)

theorem reverse {R : Type} [CommRing R] (n k : R) (p : R×R) :
    turn n k (turn n k p).swap=p.swap := by
  ext <;> simp [turn]
  ring

theorem injective {R : Type} [CommRing R] (n k : R) : Injective (turn n k) := by
  intro p q e
  exact Prod.swap_injective (by rw [←reverse n k p,e,reverse])

def width (s : ℕ) : ℕ := 3^(s*3+2)

instance (s : ℕ) : NeZero (width s) := ⟨by unfold width;positivity⟩

def castPair (s : ℕ) (p : ℤ×ℤ) : ZMod (width s) × ZMod (width s) := (p.1,p.2)

variable {n k x y : ℤ} {s : ℕ} {p q : ℤ×ℤ}

theorem cast_iter (n k : ℤ) (s l : ℕ) (p : ℤ×ℤ) :
    castPair s ((turn n k)^[l] p)=
      (turn (n:ZMod (width s)) (k:ZMod (width s)))^[l] (castPair s p) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [iterate_succ_apply',iterate_succ_apply',←ih]
    simp [castPair,turn]

theorem period (n k : ℤ) (s : ℕ) (p : ℤ×ℤ) :
    ∃ m : ℕ, 0< m ∧ m≤(width s)^2 ∧
      ∀ l, castPair s ((turn n k)^[l%m] p)=castPair s ((turn n k)^[l] p) := by
  let f := turn (n:ZMod (width s)) (k:ZMod (width s))
  have d : Injective f := injective _ _
  have g := d.mem_periodicPts (castPair s p)
  have h := minimalPeriod_pos_of_mem_periodicPts g
  refine ⟨_,h,?_,?_⟩
  · apply le_trans minimalPeriod_le_card
    rw [Fintype.card_prod,ZMod.card,sq]
  intro l
  rw [cast_iter,cast_iter]
  exact (isPeriodicPt_minimalPeriod f (castPair s p)).iterate_mod_apply l

theorem Safe.transport (v : Safe s x) (e : (y:ZMod (width s))=(x:ZMod (width s))) :
    Safe s y := by
  have h := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff x y (width s)).mp e.symm)
  unfold width at h
  push_cast at h
  obtain ⟨i,t,j⟩ := v
  refine ⟨?_,t,?_⟩
  · intro l
    exact i ((dvd_sub_right l).mp ((pow_dvd_pow _ (by omega : s*3+1≤ s*3+2)).trans h))
  rw [show y-t^3=(y-x)+(x-t^3) by ring]
  exact dvd_add h j

def Sound (s : ℕ) (p : ℤ×ℤ) := Safe s p.1 ∧ Safe s p.2
def Visible (n k : ℤ) (s : ℕ) (p : ℤ×ℤ) := ∃ l : ℕ, Sound s ((turn n k)^[l] p)

theorem Sound.transport (v : Sound s p) (h : castPair s q=castPair s p) :
    Sound s q :=
  ⟨v.1.transport (congrArg Prod.fst h),v.2.transport (congrArg Prod.snd h)⟩

theorem Visible.bound (v : Visible n k s p) :
    ∃ l : ℕ, l<(width s)^2 ∧ Sound s ((turn n k)^[l] p) := by
  obtain ⟨l,w⟩ := v
  obtain ⟨m,j,i,h⟩ := period n k s p
  exact ⟨l%m,(Nat.mod_lt _ j).trans_le i,w.transport (h l)⟩

theorem Visible.next (v : Visible n k s p) : Visible n k s (turn n k p) := by
  obtain ⟨l,h⟩ := v
  cases l with
  | succ l => exact ⟨l,by rw [←iterate_succ_apply];exact h⟩
  | zero =>
    obtain ⟨m,j,-,r⟩ := period n k s p
    have f := r m
    rw [Nat.mod_self] at f
    exact ⟨m-1,by rw [←iterate_succ_apply,show (m-1).succ=m by omega];exact h.transport f.symm⟩

theorem Visible.swap (v : Visible n k s p) : Visible n k s p.swap := by
  obtain ⟨l,h⟩ := v
  induction l generalizing p with
  | zero => exact ⟨0,h.2,h.1⟩
  | succ l ih =>
    rw [iterate_succ_apply] at h
    have g := (ih h).next
    rwa [reverse] at g

#print axioms period
#print axioms Visible.bound
#print axioms Visible.next
#print axioms Visible.swap

end Period

section Apply

open Function

variable {n k a b c d : ℤ} {s : ℕ}

def Pair (n b c : ℤ) := CubeMod n b ∧ CubeMod n c

theorem Pair.swap (p : Pair n b c) : Pair n c b := ⟨p.2,p.1⟩

theorem Pair.flip (p : Pair n b c) (r : Entry n k a b c) :
    Pair n b (c+2*a+k^3*b) := by
  refine ⟨p.1,Tune.cancel r.swap.unit p.2 (p.1.square.change ?_)⟩
  rw [mul_comm c,r.product]
  exact Int.modEq_of_dvd ⟨n-2*b,by ring⟩

theorem turn_eq (r : Entry n k a b c) : turn n k (b,c)=(c+2*a+k^3*b,b) := by
  rw [←r.level]
  simp [turn]
  ring

theorem Pair.iterate (p : Pair n b c) (r : Entry n k a b c) (j : ℕ) :
    let q := (turn n k)^[j] (b,c)
    ∃ A, Entry n k A q.1 q.2 ∧ Pair n q.1 q.2 := by
  induction j generalizing a b c with
  | zero => exact ⟨_,r,p⟩
  | succ j ih =>
    rw [iterate_succ_apply,turn_eq r]
    exact ih (p.flip r).swap r.flip.swap

theorem visible_c (r : Entry n k a b c) (v : AtThree k s)
    (l : Local 3 b) (j : Local 3 c) (h : (3:ℤ)^(s*3+1)∣c) : Visible n k s (b,c) := by
  obtain ⟨u,i⟩ := retract r v l j h
  refine ⟨1,?_⟩
  rw [iterate_one,turn_eq r]
  exact ⟨i,u⟩

theorem visible (r : Entry n k a b c) (v : AtThree k s)
    (l : Local 3 b) (j : Local 3 c) : Visible n k s (b,c) := by
  by_cases f : (3:ℤ)^(s*3+1)∣c
  · exact visible_c r v l j f
  by_cases g : (3:ℤ)^(s*3+1)∣b
  · exact (visible_c r.swap v j l g).swap
  exact ⟨0,safe_of l g,safe_of j f⟩

theorem first {x : ℤ} (v : Local (3*n) x) : CubeMod n x := Tune.from_local v

theorem third {x : ℤ} (v : Local (3*n) x) : Local 3 x := v.lower (dvd_mul_right _ _)

theorem existence (r : Entry n k a b c) (i : k≠0) (u : |n|≠1) :
    ∃ d : ℤ, Row n a b c d ∧ d≠0 ∧ a=k*d := by
  have j : k^2∣a^2 := ⟨k*b*c,by linear_combination r.conic⟩
  obtain ⟨d,t⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp j
  have g : d≠0 := by intro h;exact r.an u i (by rw [t,h,mul_zero])
  refine ⟨d,⟨r.level,?_⟩,g,t⟩
  have f := r.conic
  rw [t] at f ⊢
  apply mul_left_cancel₀ (pow_ne_zero 2 i)
  linear_combination -d*f

theorem from_pair (r : Row n a b c d) (w : Entry n k a b c) (p : Pair n b c)
    (v : Local 3 b) (z : Local 3 c) (i : k≠0) (u : |n|≠1) : Full (3*n) a b c d := by
  have y : Local 3 (a^2) := by
    rw [w.conic]
    exact ((Local.exact_cube _ _).mul v).mul z
  have g : Local n a := by
    have l : Local n b := (cube_lift w.unit p.1 v).lower (dvd_mul_left _ _)
    have m : Local n c := (cube_lift w.swap.unit p.2 z).lower (dvd_mul_left _ _)
    apply Local.unscale _ (w.unit.mul_left w.swap.unit)
    rw [show (b*c)^3*a=b*b*(c*c)*d^3 by rw [←r.cube];ring]
    exact ((l.mul l).mul (m.mul m)).mul (Local.exact_cube _ _)
  have q : Local (3*n) a := by
    by_cases j : 3∣n
    · exact g.tripled j
    exact (local_three_square (w.an u i) y).crt g (cop_three j)
  exact ⟨⟨w.an u i,q⟩,⟨w.ne u,cube_lift w.unit p.1 v⟩,
    w.swap.ne u,cube_lift w.swap.unit p.2 z⟩

#print axioms Pair.iterate
#print axioms visible
#print axioms existence
#print axioms from_pair

end Apply

end ThreeCubesResearch.Bridge.Reflect.Screen
end
