import ExceptionalCore

/-! Canceling the ramified prime on targets congruent to 3 or −3 modulo 9.
The integral coordinate of the input may have a residue unavailable to every
coordinate of any output. A quadratic construction treats this branch. -/

namespace ThreeCubesResearch.RamifiedCancellation
open SumOfThreeCubes

def core {R : Type*} [CommRing R] (u d w : R) := w^3+d*(u^2-3*d*u+9*d^2)

/-- Every cube in a representation of a target congruent to 3 modulo 9
comes from an integer congruent to 1 modulo 3. -/
theorem first_mod_three {x y z : ℤ} (e : x^3+y^3+z^3 ≡ 3 [ZMOD 9]) : x ≡ 1 [ZMOD 3] := by
  have e' : (x:ZMod 9)^3+(y:ZMod 9)^3+(z:ZMod 9)^3=3 := by
    simpa using (ZMod.intCast_eq_intCast_iff _ _ 9).2 e
  have v := (show ∀ a b c : ZMod 9, a^3+b^3+c^3=3 → a=1 ∨ a=4 ∨ a=7 by decide +kernel) _ _ _ e'
  rcases v with r|r|r
  · have h := (ZMod.intCast_eq_intCast_iff x 1 9).1 r; change x%9=1 at h; exact (show x%3=1 by omega)
  · have h := (ZMod.intCast_eq_intCast_iff x 4 9).1 r; change x%9=4 at h; exact (show x%3=1 by omega)
  · have h := (ZMod.intCast_eq_intCast_iff x 7 9).1 r; change x%9=7 at h; exact (show x%3=1 by omega)

/-- Exact criterion after prescribing new pair sum `−d` and moving the
third coordinate from `w` to `w+2d`. -/
theorem moving_third_iff (u d w : ℤ) (dn : d≠0) :
    (∃ x y : ℤ, x+y= -d ∧ core u d w=x^3+y^3+(w+2*d)^3) ↔
      ∃ v : ℤ, v≡d [ZMOD 2] ∧ (2*u-3*d)^2+3*v^2=4*(d^2+12*d*w+6*w^2) := by
  constructor
  · rintro ⟨x,y,h,e⟩
    refine ⟨x-y,(show (x-y)%2=d%2 by omega),?_⟩
    rw [show y= -d-x by omega] at e ⊢; unfold core at e
    apply mul_left_cancel₀ dn; linear_combination 4*e
  · rintro ⟨v,h,e⟩
    let x := (-d+v)/2
    let y := -d-x
    have hx : 2*x= -d+v := by change v%2=d%2 at h; dsimp [x]; omega
    refine ⟨x,y,by dsimp [y]; ring,?_⟩
    unfold core; dsimp only [y]
    have eq : 4*(w^3+d*(u^2-3*d*u+9*d^2)-(x^3+(-d-x)^3+(w+2*d)^3))=0 := by
      linear_combination d*e + 3*d*(2*x+d+v)*hx
    linarith only [eq]

def d (j : ℤ) := 108*j^2+54*j+7
def u (j : ℤ) := -594*j^2-297*j-35
def w (j : ℤ) := 2*d j
def target (j : ℤ) := core (u j) (d j) (w j)

/-- Nonlinear simultaneous representations on the opposite-residue branch.
The input has a single integral coordinate after division by 3, and that
coordinate is 2 modulo 3. All three output coordinates are 1 modulo 3. -/
theorem opposite_family (j : ℤ) :
    target j≡3 [ZMOD 9] ∧ w j≡2 [ZMOD 3] ∧ ¬3∣u j+3*d j ∧
    27*target j=(u j+3*d j)^3+(6*d j-u j)^3+(3*w j)^3 ∧
    target j=(-54*j^2+15*j+7)^3+(-54*j^2-69*j-14)^3+(4*d j)^3 := by
  have e : (target j:ZMod 9)=3 := by
    have dj : (d j:ZMod 9)=7 := (ZMod.intCast_eq_intCast_iff _ 7 9).2 (show d j%9=7 by unfold d; omega)
    have uj : (u j:ZMod 9)=1 := (ZMod.intCast_eq_intCast_iff _ 1 9).2 (show u j%9=1 by unfold u; omega)
    unfold target core w; push_cast; rw [dj,uj]; decide
  exact ⟨(ZMod.intCast_eq_intCast_iff _ 3 9).1 e,(show w j%3=2 by unfold w d; omega),
    by unfold u d; omega, (norm_identity (u j) (d j) (w j)).symm,by unfold target core u w d; ring⟩

/-- A split prime occurring exactly once in `d` occurs exactly once in
`target`. The only possible common odd prime of `d` and `u` is seven. -/
theorem precise_factor {q : ℕ} (hq : q.Prime) (q7 : 7<q) (j : ℤ)
    (h : (q:ℤ)∣d j) (one : ¬(q:ℤ)^2∣d j) : (q:ℤ)∣target j ∧ ¬(q:ℤ)^2∣target j := by
  let : Fact q.Prime := ⟨hq⟩
  have form : target j=d j*((u j)^2-3*d j*u j+17*(d j)^2) := by unfold target core w; ring
  have modq : (d j:ZMod q)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 h
  have un : (u j:ZMod q)≠0 := by
    intro z
    have id : 2*u j+11*d j=7 := by unfold u d; ring
    have seven : (7:ZMod q)=0 := by simpa [z,modq] using congrArg (Int.castRingHom (ZMod q)) id.symm
    exact (Nat.not_dvd_of_pos_of_lt (by decide) q7) ((CharP.cast_eq_zero_iff (ZMod q) q 7).1 seven)
  have no : ¬(q:ℤ)∣(u j)^2-3*d j*u j+17*(d j)^2 := by
    intro e; have em := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 e
    exact (pow_ne_zero 2 un) (by simpa [modq] using em)
  have pq : Prime (q:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hq)
  rw [form]; exact ⟨dvd_mul_of_dvd_left h _,fun e => one ((pq.coprime_iff_not_dvd.2 no).pow_left.dvd_of_dvd_mul_right e)⟩

private theorem lift_cube {x y : ℤ} (h : x≡y [ZMOD 3]) : x^3≡y^3 [ZMOD 9] := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  have ey : y=x+3*k := by omega
  apply Int.modEq_iff_dvd.mpr
  exact ⟨k*(x^2+3*x*k+3*k^2),by rw [ey]; ring⟩

/-- No primitive rational-line direction through a normalized
opposite-residue witness. A line can be parametrized with constant pair-sum
parameter `d` by taking its direction in the kernel of this linear form. -/
theorem line_content {u d w x y z I T A B C : ℤ}
    (n3 : core u d w≡3 [ZMOD 9]) (w3 : w≡ -1 [ZMOD 3]) (un : ¬3∣u) (dn : ¬3∣d)
    (line : ∀ k : ℤ, core (u+k*I) d (w+k*T)=(x+k*A)^3+(y+k*B)^3+(z+k*C)^3) :
    3∣I ∧ 3∣T ∧ 3∣A ∧ 3∣B ∧ 3∣C := by
  have eql (k : ℤ) : core (u+k*I) d (w+k*T)-((x+k*A)^3+(y+k*B)^3+(z+k*C)^3)=0 := sub_eq_zero.mpr (line k)
  have cubes : T^3=A^3+B^3+C^3 := by
    have e : 6*(T^3-(A^3+B^3+C^3))=0 := by
      dsimp [core] at eql; linear_combination eql 2-3*eql 1+3*eql 0-eql (-1)
    linarith only [e]
  have linear : 3*w^2*T+d*(2*u-3*d)*I=3*(x^2*A+y^2*B+z^2*C) := by
    have e : 6*(3*w^2*T+d*(2*u-3*d)*I-3*(x^2*A+y^2*B+z^2*C))=0 := by
      dsimp [core] at eql; linear_combination -eql 2+6*eql 1-3*eql 0-2*eql (-1)
    linarith only [e]
  have e0 : core u d w=x^3+y^3+z^3 := by simpa using line 0
  have pos {xx yy zz : ℤ} (h : xx^3+yy^3+zz^3 ≡ 3 [ZMOD 9]) :
      xx≡1 [ZMOD 3] ∧ yy≡1 [ZMOD 3] ∧ zz≡1 [ZMOD 3] := by
    refine ⟨first_mod_three h,first_mod_three (y:=zz) (z:=xx) ?_,first_mod_three (y:=xx) (z:=yy) ?_⟩ <;> convert h using 1 <;> ring
  obtain ⟨xx,yy,zz⟩ := pos (e0 ▸ n3)
  have x1 : (x:ZMod 3)=1 := (ZMod.intCast_eq_intCast_iff x 1 3).2 xx
  have y1 : (y:ZMod 3)=1 := (ZMod.intCast_eq_intCast_iff y 1 3).2 yy
  have z1 : (z:ZMod 3)=1 := (ZMod.intCast_eq_intCast_iff z 1 3).2 zz
  have w1 : (w:ZMod 3)= -1 := by simpa using (ZMod.intCast_eq_intCast_iff w (-1) 3).2 w3
  have u0 : (u:ZMod 3)≠0 := fun h => un ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h)
  have d0 : (d:ZMod 3)≠0 := fun h => dn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h)
  have zero3 : (3:ZMod 3)=0 := by decide
  have mult : (d:ZMod 3)*(2*(u:ZMod 3))≠0 := mul_ne_zero d0 (mul_ne_zero (by decide) u0)
  have iz : (I:ZMod 3)=0 := by
    have e := congrArg (Int.castRingHom (ZMod 3)) linear
    exact (mul_eq_zero.mp (show (d:ZMod 3)*(2*(u:ZMod 3))*(I:ZMod 3)=0 by simpa [zero3] using e)).resolve_left mult
  obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 iz
  change I=3*j at hj
  have lc : w^2*T+d*(2*u-3*d)*j=x^2*A+y^2*B+z^2*C := by rw [hj] at linear; linarith only [linear]
  have cube3 (s : ZMod 3) : s^3=s := (show ∀ v : ZMod 3, v^3=v by decide +kernel) s
  have tm : (T:ZMod 3)=(A:ZMod 3)+B+C := by simpa [cube3] using congrArg (Int.castRingHom (ZMod 3)) cubes
  have jm : (j:ZMod 3)=0 := by
    have e := congrArg (Int.castRingHom (ZMod 3)) lc
    have m : (d:ZMod 3)*(2*(u:ZMod 3))*(j:ZMod 3)=0 := by
      simpa [w1,x1,y1,z1,zero3,tm] using e
    exact (mul_eq_zero.mp m).resolve_left mult
  obtain ⟨l,hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 jm
  change j=3*l at hl
  have i9 : I≡0 [ZMOD 9] := (show I%9=0 by omega)
  have ui (k : ℤ) : u+k*I≡u [ZMOD 9] := by simpa using (Int.ModEq.refl k).mul i9 |>.add_left u
  have inorm (k : ℤ) : d*((u+k*I)^2-3*d*(u+k*I)+9*d^2) ≡ d*(u^2-3*d*u+9*d^2) [ZMOD 9] :=
    (((ui k).pow 2).sub ((ui k).mul_left (3*d)) |>.add_right _).mul_left _
  have wcube : w^3≡ -1 [ZMOD 9] := by simpa using lift_cube w3
  have resid : d*(u^2-3*d*u+9*d^2)≡4 [ZMOD 9] := by
    unfold core at n3; change w^3%9=8 at wcube; change (w^3+d*(u^2-3*d*u+9*d^2))%9=3 at n3; change _%9=4; omega
  have t3 : 3∣T := by
    by_contra h
    have te : IsCoprime T (3:ℤ) := ((show Prime (3:ℤ) by norm_num).coprime_iff_not_dvd.2 h).symm
    obtain ⟨v,s,vs⟩ := te
    let k := -w*v
    have wk : w+k*T ≡ 0 [ZMOD 3] := Int.modEq_iff_dvd.2 ⟨-w*s,by dsimp [k]; linear_combination w*vs⟩
    have q : core (u+k*I) d (w+k*T)≡4 [ZMOD 9] := by
      unfold core; simpa using (lift_cube wk).add ((inorm k).trans resid)
    exact mod_9_of_isSumOfThreeCubes _ ⟨_,_,_,line k⟩ (.inl q)
  have wnext : w+T≡w [ZMOD 3] := by obtain ⟨v,hv⟩ := t3; change (w+T)%3=w%3; omega
  have nnext : core (u+I) d (w+T)≡3 [ZMOD 9] := by
    exact (show core (u+I) d (w+T)≡core u d w [ZMOD 9] from (lift_cube wnext).add (by simpa using inorm 1)).trans n3
  have e1 : core (u+I) d (w+T)=(x+A)^3+(y+B)^3+(z+C)^3 := by simpa using line 1
  obtain ⟨xa,yb,zc⟩ := pos (e1 ▸ nnext)
  change x%3=1 at xx; change y%3=1 at yy; change z%3=1 at zz
  change (x+A)%3=1 at xa; change (y+B)%3=1 at yb; change (z+C)%3=1 at zc
  exact ⟨⟨j,hj⟩,t3,by omega,by omega,by omega⟩

/-- For every split prime above 7, some target of the opposite-residue
family has valuation exactly one there. Its cube-free kernels are unbounded. -/
theorem all_split_factors {q : ℕ} (hq : q.Prime) (split : q%3=1) (q7 : 7<q) :
    ∃ j : ℤ, (q:ℤ)∣target j ∧ ¬(q:ℤ)^2∣target j := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card (G:=(ZMod q)ˣ) 3 (by rw [Fintype.card_units,ZMod.card]; omega)
  have v3 : v^3=1 := by rw [←hv]; exact pow_orderOf_eq_one _
  have vn : (v:ZMod q)≠1 := by intro e; have h1 : v=1 := Units.ext e; simp [h1] at hv
  have ve : (v:ZMod q)^3=1 := congrArg (fun a : (ZMod q)ˣ => (a:ZMod q)) v3
  have poly : (v:ZMod q)^2+v+1=0 := (mul_eq_zero.mp (show ((v:ZMod q)-1)*((v:ZMod q)^2+v+1)=0 by linear_combination ve)).resolve_left (sub_ne_zero.mpr vn)
  have small (n : ℕ) (lo : 0<n) (hi : n<q) : (n:ZMod q)≠0 := fun e => (Nat.not_dvd_of_pos_of_lt lo hi) ((CharP.cast_eq_zero_iff (ZMod q) q n).1 e)
  have t2 : (2:ZMod q)≠0 := small 2 (by decide) (by omega)
  have t3 : (3:ZMod q)≠0 := small 3 (by decide) (by omega)
  have t18 : (18:ZMod q)≠0 := by rw [show (18:ZMod q)=2*3^2 by ring]; exact mul_ne_zero t2 (pow_ne_zero 2 t3)
  let j : ℤ := (((v:ZMod q)-4)/18).val
  have index : (v:ZMod q)=18*(j:ZMod q)+4 := by dsimp [j]; simp only [Int.cast_natCast,ZMod.natCast_zmod_val]; field_simp; ring
  have z : (d j:ZMod q)=0 := by
    apply (mul_eq_zero.mp (show (3:ZMod q)*(d j:ZMod q)=0 by unfold d; push_cast; rw [index] at poly; linear_combination poly)).resolve_left t3
  have dj := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 z
  by_cases h : (q:ℤ)^2∣d j
  · have deriv : ¬(q:ℤ)∣216*j+54 := by
      intro div
      have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 div
      have nz : (108:ZMod q)≠0 := by rw [show (108:ZMod q)=2^2*3^3 by ring]; exact mul_ne_zero (pow_ne_zero 2 t2) (pow_ne_zero 3 t3)
      apply nz
      unfold d at z; push_cast at z e
      linear_combination 432*z-(216*(j:ZMod q)+54)*e
    have shift : d (j+q)=d j+(q:ℤ)*(216*j+54+108*(q:ℤ)) := by unfold d; ring
    refine ⟨j+q,precise_factor hq q7 _ (shift ▸ dvd_add dj (dvd_mul_right _ _)) ?_⟩
    intro h'
    obtain ⟨g,hg⟩ := h; obtain ⟨k,hk⟩ := h'
    apply deriv; refine ⟨k-g-108,?_⟩
    apply mul_left_cancel₀ (show (q:ℤ)≠0 by exact_mod_cast hq.ne_zero)
    linear_combination hk-hg-shift
  exact ⟨j,precise_factor hq q7 _ dj h⟩

/-- All the coordinates of a direction on such a line actually vanish.
After removing a common factor 3, interpolation at 0,3,6,9 recovers a line
at every integer parameter. This permits descent in the sum of absolute values. -/
theorem line_vanishes {u d w x y z I T A B C : ℤ}
    (n3 : core u d w≡3 [ZMOD 9]) (w3 : w≡ -1 [ZMOD 3]) (un : ¬3∣u) (dn : ¬3∣d)
    (line : ∀ k : ℤ, core (u+k*I) d (w+k*T)=(x+k*A)^3+(y+k*B)^3+(z+k*C)^3) :
    I=0 ∧ T=0 ∧ A=0 ∧ B=0 ∧ C=0 := by
  let size (i t a b c : ℤ) := i.natAbs+t.natAbs+a.natAbs+b.natAbs+c.natAbs
  generalize eqSize : size I T A B C=N
  induction N using Nat.strong_induction_on generalizing I T A B C with
  | h N ih =>
    obtain ⟨⟨i,rfl⟩,⟨t,rfl⟩,⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩ := line_content n3 w3 un dn line
    by_cases already : i=0 ∧ t=0 ∧ a=0 ∧ b=0 ∧ c=0
    · simpa using already
    have next (k : ℤ) : core (u+k*i) d (w+k*t)=(x+k*a)^3+(y+k*b)^3+(z+k*c)^3 := by
      have e : 162*(core (u+k*i) d (w+k*t)-((x+k*a)^3+(y+k*b)^3+(z+k*c)^3))=0 := by
        dsimp only [core] at line ⊢
        linear_combination -(k-3)*(k-6)*(k-9)*line 0 + 3*k*(k-6)*(k-9)*line 1
          - 3*k*(k-3)*(k-9)*line 2 + k*(k-3)*(k-6)*line 3
      linarith only [e]
    have pos : 0 < size i t a b c := by
      dsimp only [size]; by_contra! h; apply already
      simp only [Nat.le_zero, Nat.add_eq_zero_iff, Int.natAbs_eq_zero] at h; tauto
    have decrease : size i t a b c<N := by
      dsimp only [size] at eqSize pos ⊢
      norm_num [Int.natAbs_mul] at eqSize
      omega
    exact (already (ih _ decrease next rfl)).elim

end ThreeCubesResearch.RamifiedCancellation
