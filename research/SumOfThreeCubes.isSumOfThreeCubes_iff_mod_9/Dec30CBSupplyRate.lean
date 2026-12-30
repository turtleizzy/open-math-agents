import Dec30CBSupplyMass

/-! A positive logarithmic coefficient for any realized list of sign-ratio cubes with one noncube. -/

noncomputable section
namespace ThreeCubesResearch.Bridge.Supply

open NumberField CubeDetect
open scoped Classical

set_option maxHeartbeats 2500000

section Products

open Filter Topology

structure Atom where
  x : ℤ
  y : ℤ
  non : x^2-6*y^2≠0

def Atom.norm (a : Atom) := a.x^2-6*a.y^2

def Atom.compose (a b : Atom) : Atom :=
  ⟨a.x*b.x+6*a.y*b.y,a.x*b.y+a.y*b.x,by
    have h := mul_ne_zero a.non b.non
    convert h using 1
    ring⟩

instance : Mul Atom := ⟨Atom.compose⟩

theorem Atom.norm_mul (a b : Atom) : (a*b).norm=a.norm*b.norm := by
  change (a.compose b).norm=_
  unfold Atom.compose Atom.norm
  dsimp only
  ring

def UnitAt (p : ℕ) (a : Atom) : Prop := (a.norm:ZMod p)≠0
def Base (L p : ℕ) := 6<p ∧ Test L 1 0 p
def Split (L : ℕ) (a : Atom) := Test L (first a.x a.y) (second a.x a.y)
def Clean (p : ℕ) (T : List Atom) := ∀ a ∈ T, UnitAt p a
def Gate (L : ℕ) (T : List Atom) (a : Atom) (p : ℕ) : Prop :=
  Base L p ∧ Clean p (a::T) ∧ ¬Split L a p ∧ ∀ b ∈ T, Split L b p

variable {L p : ℕ} {a b : Atom} {T : List Atom}

theorem UnitAt.mul [Fact p.Prime] (i : UnitAt p a) (j : UnitAt p b) : UnitAt p (a*b) := by
  unfold UnitAt at *
  rw [Atom.norm_mul,Int.cast_mul]
  exact mul_ne_zero i j

theorem almost_clean (T : List Atom) : ∀ᶠ p in atTop, Clean p T := by
  induction T with
  | nil => exact Eventually.of_forall fun _ _ h => (List.not_mem_nil h).elim
  | cons a t ih =>
    filter_upwards [ih,eventually_gt_atTop a.norm.natAbs] with p i h b j
    rcases List.mem_cons.mp j with rfl|j
    · exact PellGrid.away b.non h
    exact i b j

theorem split_base (h : Split L a p) : Test L 1 0 p := by
  obtain ⟨i,j,r,e,u,-⟩ := h
  exact ⟨i,j,r,e,u,1,by simp⟩

def Atom.ev (a : Atom) (r : ZMod p) := (first a.x a.y : ZMod p)+second a.x a.y*r

variable [Fact p.Prime] {r : ZMod p}

theorem Atom.ev_mul (e : r^2=6) (a b : Atom) : (a*b).ev r=a.ev r*b.ev r := by
  change (a.compose b).ev r=_
  unfold Atom.compose Atom.ev
  dsimp only
  rw [value e,value e,value e]
  push_cast
  have h (x y z t : ZMod p) :
      x*z+6*y*t+(x*t+y*z)*r=(x+y*r)*(z+t*r) := by linear_combination -y*t*e
  have i (x y z t : ZMod p) :
      x*z+6*y*t-(x*t+y*z)*r=(x-y*r)*(z-t*r) := by linear_combination -y*t*e
  rw [h,i]
  ring

theorem Atom.ev_nonzero (e : r^2=6) (i : UnitAt p a) : a.ev r≠0 := by
  unfold Atom.ev
  rw [value e]
  exact mul_ne_zero (both e i).1 (pow_ne_zero _ (both e i).2)

theorem split_iff (g : Base L p) (e : r^2=6) (i : UnitAt p a) :
    Split L a p ↔ AP.Local p (a.ev r) := by
  constructor
  · rintro ⟨-,-,s,f,-,h⟩
    exact (paint f h (norm _ _) i e).2
  intro h
  obtain ⟨t,j,u,s,-⟩ := g.2.2.2
  have l : ((-2:ℤ):ZMod p)≠0 := PellGrid.away (by decide) (lt_trans (by decide) g.1)
  exact ⟨g.2.1,g.2.2.1,r,e,(paint j u (show (4:ℤ)^2-6*2^2=(-2)^3 by decide) l e).2,h⟩

#print axioms Atom.ev_mul
#print axioms split_iff

end Products

section Identity

open Filter Topology

variable {L p : ℕ} {a b : Atom} {T : List Atom}

theorem Gate.unfolded (g : Base L p) (x : UnitAt p a) (y : Clean p T)
    (z : ∀ u ∈ T, Split L u p) : Gate L T a p ↔ ¬Split L a p := by
  exact ⟨fun i => i.2.2.1,fun i => ⟨g,by simpa [Clean] using And.intro x y,i,z⟩⟩

theorem Gate.shorten (v : Gate L (b::T) a p) :
    Gate L T a p ∧ Gate L T (a*b) p ∧ Gate L T (a*(b*b)) p := by
  obtain ⟨g,j,l,i⟩ := v
  have : Fact p.Prime := ⟨g.2.1⟩
  obtain ⟨r,e,-⟩ := g.2.2.2
  have x := j a (by simp)
  have y := j b (by simp)
  have z : Clean p T := fun u v => j u (by simp [v])
  have d (u) (v : u∈T) := i u (by simp [v])
  rw [Gate.unfolded g x z d,Gate.unfolded g (x.mul y) z d,
    Gate.unfolded g (x.mul (y.mul y)) z d,split_iff g e (x.mul y),
    split_iff g e (x.mul (y.mul y)),Atom.ev_mul e,Atom.ev_mul e,Atom.ev_mul e]
  refine ⟨l,?_,?_⟩
  · exact fun t => l ((split_iff g e x).mpr (AP.Local.remove (Atom.ev_nonzero e y)
      ((split_iff g e y).mp (i b (by simp))) t))
  obtain ⟨h,t⟩ := (split_iff g e y).mp (i b (by simp))
  exact fun q => l ((split_iff g e x).mpr (AP.Local.remove
    (mul_ne_zero (Atom.ev_nonzero e y) (Atom.ev_nonzero e y))
    ⟨h*h,by rw [mul_pow,t]⟩ q))

theorem identity (d : 3∣L) (j : Clean p (a::b::T)) :
    flag (Gate L T a) p + flag (Gate L T (a*b)) p + flag (Gate L T (a*(b*b))) p -
      2*flag (Gate L T b) p = 3*flag (Gate L (b::T) a) p := by
  by_cases v : Base L p ∧ ∀ u ∈ T, Split L u p
  · obtain ⟨g,t⟩ := v
    have : Fact p.Prime := ⟨g.2.1⟩
    obtain ⟨r,e,-⟩ := g.2.2.2
    have x := j a (by simp)
    have y := j b (by simp)
    have z : Clean p T := fun u v => j u (by simp [v])
    obtain ⟨m,n,h,i,l,f⟩ := AP.residue (d.trans g.2.2.1)
      (Atom.ev_nonzero e x) (Atom.ev_nonzero e y)
    have b₁ : Gate L (b::T) a p ↔ Split L b p ∧ ¬Split L a p := by
      simp [Gate,g,j]
      tauto
    simp only [flag,b₁,Gate.unfolded g x z t,Gate.unfolded g y z t,
      Gate.unfolded g (x.mul y) z t,Gate.unfolded g (x.mul (y.mul y)) z t,
      split_iff g e x,split_iff g e y,split_iff g e (x.mul y),split_iff g e (x.mul (y.mul y)),
      Atom.ev_mul e,←pow_two,h,i,l,f,ite_not]
    exact AP.flags m n
  have w (u : Atom) : ¬Gate L T u p := fun t => v ⟨t.1,t.2.2.2⟩
  have u : ¬Gate L (b::T) a p := fun t => w a t.shorten.1
  simp [flag,w,u]

#print axioms Gate.shorten
#print axioms identity

end Identity

section Rate

open Filter Topology

variable {L p : ℕ} {a b : Atom} {T : List Atom}
variable {A B : ℕ → Prop} {w u : ℝ}

theorem step (d : 3∣L) (h : Rate (Gate L T a) w)
    (i : Rate (Gate L T (a*b)) w) (j : Rate (Gate L T (a*(b*b))) w)
    (k : Rate (Gate L T b) u) :
    Rate (Gate L (b::T) a) ((w+w+w-2*u)/3) := by
  let A := Gate L T a
  let B := Gate L T (a*b)
  let C := Gate L T (a*(b*b))
  let D := Gate L T b
  let f (p : ℕ) := flag A p+flag B p+flag C p-2*flag D p
  obtain ⟨r,h⟩ := h
  obtain ⟨s,i⟩ := i
  obtain ⟨t,j⟩ := j
  obtain ⟨l,k⟩ := k
  apply AP.correction (F:=f) (c:=r+s+t-2*l) _ (by norm_num)
  · filter_upwards [almost_clean (a::b::T)] with p j
    exact identity d j
  apply (((h.add i).add j).sub (k.const_mul 2)).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have v : 1< z := hz
  have e : CubeDetect.value f z=CubeDetect.value (flag A) z+CubeDetect.value (flag B) z+CubeDetect.value (flag C) z-2*CubeDetect.value (flag D) z := by
    apply HasSum.tsum_eq
    apply ((((flag_sum A v).hasSum.add (flag_sum B v).hasSum).add (flag_sum C v).hasSum).sub
      ((flag_sum D v).hasSum.mul_left 2)).congr_fun
    intro p
    unfold f
    ring
  rw [e]
  unfold A B C D
  ring


theorem eventually_same (v : Rate A w) (i : ∀ᶠ p : ℕ in atTop, A p ↔ B p) : Rate B w := by
  obtain ⟨c,h⟩ := v
  rw [←div_one w]
  apply AP.correction h one_ne_zero
  filter_upwards [i] with p hp
  simp [flag,hp]

theorem infinite (h : Rate A w) (g : 0<w) : {p| A p}.Infinite := by
  intro t
  obtain ⟨N,j⟩ := t.bddAbove
  have r : Rate A 0 := by
    apply AP.zero_rate
    filter_upwards [eventually_gt_atTop N] with p z i
    exact (not_lt_of_ge (j i)) z
  have y := tendsto_nhds_unique h.difference r.difference
  rw [zero_mul] at y
  exact (mul_pos g (Real.log_pos (by norm_num : (1:ℝ)<2))).ne' y

variable {K : Type} [Field K] [NumberField K]

theorem begin_rate (A : Atlas K L 1 0) (h : 0<L) (d : 6∣L) (g : Gate L [] a p) :
    Rate (Gate L [] a) (2/(3*(Module.finrank ℚ K:ℝ))) := by
  obtain ⟨b,i,v,-⟩ := g
  have : Fact p.Prime := ⟨b.2.1⟩
  obtain ⟨r,e,-⟩ := b.2.2.2
  have n := A.noncube d b.2 b.1 e (i a (by simp))
    (fun z => v ((split_iff b e (i a (by simp))).mpr z))
  obtain ⟨F,k,l,⟨c⟩,q⟩ := extend A h (dvd_trans (by decide : 3∣6) d) n
  have x := A.rate h d (show (1:ℤ)^2-6*0^2=1^3 by decide) one_ne_zero
  have y := c.rate h d (norm _ _) a.non
  rw [q,Nat.cast_mul,Nat.cast_ofNat] at y
  have e : 2/(3*(Module.finrank ℚ K:ℝ))=
      1/(Module.finrank ℚ K:ℝ)-1/((Module.finrank ℚ K:ℝ)*3) := by ring
  rw [e]
  apply eventually_same (x.sub y (fun _ => split_base (a:=a)) (D:=fun q =>
    Test L 1 0 q ∧ ¬Split L a q) (fun _ => Iff.rfl))
  filter_upwards [eventually_gt_atTop 6,almost_clean [a]] with q i j
  simp [Base,Gate,i,j]

#print axioms step
#print axioms infinite
#print axioms begin_rate

end Rate

section Progress

open Filter

variable {K : Type} [Field K] [NumberField K] {L p : ℕ} {a b : Atom} {T : List Atom}

theorem progress (h : 0<L) (d : 6∣L) (T : List Atom) :
    ∃ w : ℝ, 1/(9*(L.totient:ℝ)*3^T.length) ≤ w ∧
      ∀ a p, Gate L T a p → Rate (Gate L T a) w := by
  have u : (0:ℝ)<L.totient := by exact_mod_cast Nat.totient_pos.mpr h
  induction T with
  | nil =>
    have : NeZero L := ⟨h.ne'⟩
    obtain ⟨K,f,k,⟨A⟩,z⟩ := principal L
    refine ⟨_,?_,fun _ _ v => begin_rate A h d v⟩
    simp only [List.length_nil,pow_zero,mul_one]
    have g : (0:ℝ)<Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have i : (Module.finrank ℚ K:ℝ)≤(L.totient:ℝ)*2*3 := by exact_mod_cast z
    linarith
  | cons b T ih =>
    obtain ⟨w,l,i⟩ := ih
    have step_rate {v : ℝ} (q : Rate (Gate L T b) v) (e : v≤w) :
        ∃ r : ℝ, 1/(9*(L.totient:ℝ)*3^(b::T).length) ≤ r ∧
          ∀ a p, Gate L (b::T) a p → Rate (Gate L (b::T) a) r := by
      refine ⟨(w+w+w-2*v)/3,?_,?_⟩
      · rw [List.length_cons,pow_succ,←mul_assoc,←div_div]
        linarith
      intro a p f
      obtain ⟨x,y,z⟩ := f.shorten
      exact step ((show 3∣6 by decide).trans d) (i _ _ x) (i _ _ y) (i _ _ z) q
    by_cases j : ∃ p, Gate L T b p
    · obtain ⟨p,g⟩ := j
      exact step_rate (i _ _ g) le_rfl
    push Not at j
    exact step_rate (AP.zero_rate (Eventually.of_forall j))
      ((show 0≤1/(9*(L.totient:ℝ)*3^T.length) by positivity).trans l)

theorem Gate.infinite (v : Gate L T a p) (h : 0<L) (d : 6∣L) :
    {q | Gate L T a q}.Infinite := by
  obtain ⟨w,g,i⟩ := progress h d T
  have u : (0:ℝ)<L.totient := by exact_mod_cast Nat.totient_pos.mpr h
  exact Supply.infinite (i a p v) (lt_of_lt_of_le (by positivity) g)

#print axioms progress
#print axioms Gate.infinite

end Progress

end ThreeCubesResearch.Bridge.Supply
end
