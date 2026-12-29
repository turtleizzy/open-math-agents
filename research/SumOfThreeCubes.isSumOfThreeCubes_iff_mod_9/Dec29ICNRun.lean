import Dec29ICNSign
import Dec29ICNGrowth

/-! A backwards exchange path of any length. -/
namespace ThreeCubesResearch.ICN

structure Path (n : ℕ) (p h x y r : ℤ) : Prop where
  adj : Adj p (p*h) x y
  trace : wall h (p*h) x y r
  nz : y ≠ 0
  low : (n:ℤ) ≤ |y|
  high : (n:ℤ) < |x|
  seed : n=0 → x=1 ∧ |y|=1
  large : 0<n → Large p x y
  residue : (p:F)≠0 → (h:F)≠0 → state p h x y r = mark n p h
  at3 : (p:F)=0 → ((x:F),(y:F))=dry n

variable {n : ℕ} {p h x y a s : ℤ}

theorem initial (p h : ℤ) : ∃ x y r, Path 0 p h x y r := by
  by_cases ep : (p:F)=0
  · refine ⟨1,-1,-h+1-p*h,⟨⟨1,0,by ring⟩, by simp, by simp⟩,?_,
      by decide,by decide,by decide,by decide,by intro f;omega,?_,?_⟩
    · unfold wall;ring
    · exact fun k => (k ep).elim
    · simp [dry]
  refine ⟨1,1,h+1+p*h,⟨⟨1,0,by ring⟩,by simp,by simp⟩,?_,
      by decide,by decide,by decide,by decide,by intro f;omega,?_,?_⟩
  · unfold wall;ring
  · intro _ _
    simp [state,mark]
    ring
  exact fun k => (ep k).elim

theorem Path.up {q : ℤ} (hp : 2≤p) (e : p≤q) (v : Path n q (q*h) x y s)
    (j : y*a=x^3+q) : Large p a x := by
  have hh : 2 ≤ q := by omega
  suffices l : Large q a x from ⟨e.trans_lt l.above,l.nz,l.square,l.slope⟩
  by_cases z : n=0
  · obtain ⟨hx,hy⟩ := v.seed z
    have f := congrArg abs j
    rw [abs_mul,hy,one_mul,hx,one_pow,abs_of_pos (show 0<1+q by omega)] at f
    exact start_large hh f (by rw [hx,abs_one])
  exact (v.large (by omega)).next hh j

theorem dry_update (j : y*a=x^3+p*h)
    (v : ((x:F),(y:F))=dry n) (ep : (p:F)=0) :
    ((a:F),(x:F))=dry (n+1) := by
  have w := congrArg (fun z : ℤ => (z:F)) j
  push_cast at w
  rw [ep,zero_mul,add_zero,show ∀ z:F, z^3=z by decide] at w
  have m := (dry_unit n).2
  rw [←v] at m
  rw [dry,←v]
  simp only [Prod.mk.injEq, and_true]
  change (y:F)^2 = 1 at m
  linear_combination -(a:F)*m + (y:F)*w

theorem build (n : ℕ) (hp : 2≤p) (hh : 1≤h) :
    ∃ x y r, Path n p h x y r := by
  induction n generalizing p h with
  | zero => exact initial p h
  | succ k ih =>
    have ph : p≤p*h := by nlinarith
    obtain ⟨x,y,s,v⟩ := ih (p:=p*h) (h:=p*h*h) (by omega) (by nlinarith)
    obtain ⟨a,j⟩ := v.adj.first
    have l := v.up hp ph j.symm
    have e := v.adj
    rw [show p*h*(p*h*h)=(p*h)^2*h by ring] at e
    have aj := e.backward (p:=p) (h:=h) rfl j.symm
    obtain ⟨r,tr⟩ := aj.trace
    have w := v.trace
    rw [show p*h*(p*h*h)=(p*h)^2*h by ring] at w
    have na : a≠0 := abs_pos.mp (by have := l.above; omega)
    obtain ⟨u,t⟩ := backward_trace tr w j.symm na l.nz v.nz
    refine ⟨a,x,r,aj,tr,l.nz,?_,?_,by omega,fun _ => l,?_,?_⟩
    · have := v.high
      omega
    · have h1 := v.high
      have h2 := l.square
      rw [Nat.cast_succ]
      nlinarith
    · intro ep eh
      rw [state_update ep eh u t]
      have m := v.residue (by push_cast;exact mul_ne_zero ep eh)
        (by push_cast;exact mul_ne_zero (mul_ne_zero ep eh) eh)
      rw [show p*h*h=p*h^2 by ring] at m
      rw [m,mark]
      push_cast
      rfl
    intro ep
    exact dry_update j.symm (v.at3 (by push_cast;rw [ep,zero_mul])) ep

#print axioms initial
#print axioms dry_update
#print axioms build
end ThreeCubesResearch.ICN
