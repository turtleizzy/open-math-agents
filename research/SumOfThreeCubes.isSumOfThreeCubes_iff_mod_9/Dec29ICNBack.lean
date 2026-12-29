import Dec29ICNMark
import Dec29ICNBound

/-! Descending from the selected terminal seed to the marked first pair. -/
namespace ThreeCubesResearch.ICN

variable {k i : ℕ} {p x y a : ℤ} {t s : Mark k}

structure GoodPair (p : ℤ) (t s : Mark k) (i : ℕ) (x y : ℤ) : Prop where
  adj : Adj (lev p i) (lev p (i+1)) x y
  large : Large (lev p i) x y
  left : (x:Mark k)=(strand p t s i).1
  right : (y:Mark k)=(strand p t s i).2

theorem good_step (v : Admissible p t s)
    (ad : Adj (lev p (i+1)) (lev p (i+1+1)) x y)
    (l : (x:Mark k)=(strand p t s (i+1)).1)
    (r : (y:Mark k)=(strand p t s (i+1)).2)
    (e : y*a=x^3+lev p (i+1)) (g : Large (lev p i) a x) :
    GoodPair p t s i a x := by
  rw [lev_push] at ad
  obtain ⟨f,j⟩ := strand_step (v.units i).1
  refine ⟨ad.backward (lev_move p i).1.symm e,g,?_,l.trans f⟩
  apply (mark_unit (v.units (i+1)).2).mul_right_cancel
  have d := congrArg (fun u : ℤ => (u:Mark k)) e
  push_cast at d
  rw [l,r,f,mul_comm] at d
  exact d.trans j.symm

theorem first_large (hp : 2≤p) (u : 1 < y) (x0 : x≠0)
    (h : (y+1)*(|x|^3+1)<(i:ℤ)) (e : y*a=x^3+lev p (i+1)) :
    Large (lev p i) a x := by
  obtain ⟨q,j⟩ := lev_grows hp i
  rw [(lev_move p i).1] at e
  have wx : 1≤|x| := by have := abs_pos.mpr x0;omega
  have v : 1≤|x|^3 := one_le_pow₀ wx
  have g : |x|^2≤|x|^3 := pow_le_pow_right₀ wx (by decide)
  have w : -( |x|^3 )≤x^3 := by rw [←abs_pow];exact neg_abs_le _
  have m : lev p i*(|x|^3+1) < a := by
    apply lt_of_mul_lt_mul_left _ (show 0≤y by omega)
    have l := mul_lt_mul_of_pos_left (h.trans j) (show 0 < lev p i by omega)
    nlinarith [mul_le_mul_of_nonneg_right q (by omega : 0≤|x|^3+1)]
  have z : |x|^3 < |a| := by nlinarith [le_abs_self a]
  have q' : lev p i < |a| := by nlinarith [le_abs_self a]
  refine ⟨q',x0,g.trans_lt z,?_⟩
  rw [←abs_pow] at z
  have m' := size_mono (pow_ne_zero 3 x0) z.le
  rw [size_pow,Nat.cast_ofNat] at m'
  linarith [mul_le_mul_of_nonneg_right rho_bounds.2.le (size_nonneg x0)]

theorem start_pair (v : Admissible p t s) (hp : 2≤p)
    (u : Terminal p k i (strand p t s (i+1)).1 (strand p t s (i+1)).2 x y) :
    ∃ a, GoodPair p t s i a x := by
  obtain ⟨a,h⟩ := u.adj.first
  exact ⟨a, good_step v u.adj u.left u.right h.symm
    (first_large hp u.pos u.nz u.large h.symm)⟩

theorem GoodPair.back (u : GoodPair p t s (i+1) x y) (v : Admissible p t s) (hp : 2≤p) :
    ∃ a, GoodPair p t s i a x ∧ |y|< |x| := by
  obtain ⟨a,h⟩ := u.adj.first
  have g := (lev_grows hp (i+1)).1
  have l := u.large.next (by omega) h.symm
  have m : lev p i ≤ lev p (i+1) := by
    obtain ⟨q,j⟩ := lev_grows hp i
    rw [(lev_move p i).1]
    exact le_mul_of_one_le_right (by omega) (by omega)
  refine ⟨a,good_step v u.adj u.left u.right h.symm
    ⟨m.trans_lt l.above,l.nz,l.square,l.slope⟩,?_⟩
  nlinarith [u.large.square,abs_pos.mpr u.large.nz]

theorem GoodPair.descend (n : ℕ) (v : Admissible p t s) (hp : 2≤p)
    (u : GoodPair p t s (i+n) x y) :
    ∃ X Y, GoodPair p t s i X Y ∧ |y|+n≤|Y| := by
  induction n generalizing x y with
  | zero => exact ⟨x,y,u,by simp⟩
  | succ n ih =>
    obtain ⟨a,g,l⟩ := u.back v hp
    obtain ⟨X,Y,h,r⟩ := ih g
    exact ⟨X,Y,h,by omega⟩

def PrimeInput (p : ℤ) (k : ℕ) : Prop :=
  ∀ a b : Mark k, red k a≠0 → red k b= -1 → Ample p k a b

theorem marked_pair (w : PrimeInput p k) (hp : 2≤p) (v : Admissible p t s) (B : ℤ) :
    ∃ x y : ℤ, Adj p p x y ∧ Large p x y ∧ B < |y| ∧ (x:Mark k)=t ∧ (y:Mark k)=s := by
  obtain ⟨D,hD,_,A,hA⟩ := pack_period p t s
  have ma := hA (D*A) (dvd_mul_right _ _) (le_mul_of_one_le_left (Nat.zero_le _) hD)
  obtain ⟨j,hj⟩ := ma.2
  have b : red k (strand p t s (A+1)).2= -1 := by rw [hj];exact v.end j
  have z := w _ _ (v.units (A+1)).1 b
  obtain ⟨i,a,c,di,bi,u⟩ := z.terminal hp D (max A B.toNat) hD
  rw [←(hA i di (by omega)).1] at u
  obtain ⟨g,h⟩ := start_pair v hp u
  obtain ⟨x,y,f,l⟩ := GoodPair.descend (i:=0) i v hp (by simpa using h :
    GoodPair p t s (0+i) g a)
  obtain ⟨ad,bg,ll,rr⟩ := f
  rw [(lev_move p 0).1,(lev_base p).1,(lev_base p).2,mul_one] at ad
  rw [(lev_base p).1] at bg
  exact ⟨x,y,ad,bg,by have := abs_nonneg a;omega,ll,rr⟩

#print axioms first_large
#print axioms marked_pair
end ThreeCubesResearch.ICN
