import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Positivity

/-! A cubic residue obstruction in a monogenic pure cubic order. -/

namespace ThreeCubesResearch.Residual646Criterion

variable {m : ℤ}

@[ext] structure Row (m : ℤ) where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

def norm (v : Row m) : ℤ := v.a^3+m*v.b^3+m^2*v.c^3-3*m*v.a*v.b*v.c
def prod (v w : Row m) : Row m :=
  ⟨v.a*w.a+m*(v.b*w.c+v.c*w.b),v.a*w.b+v.b*w.a+m*v.c*w.c,
    v.a*w.c+v.b*w.b+v.c*w.a⟩
def adj (v : Row m) : Row m := ⟨v.a^2-m*v.b*v.c,m*v.c^2-v.a*v.b,v.b^2-v.a*v.c⟩

theorem norm_prod (v w : Row m) : norm (prod v w)=norm v*norm w := by unfold norm prod;ring
theorem norm_adj (v : Row m) : norm (adj v)=(norm v)^2 := by unfold norm adj;ring

abbrev U (m : ℤ) := {v : Row m // norm v=1}

instance : CommGroup (U m) where
  one := ⟨⟨1,0,0⟩,by simp [norm]⟩
  mul x y := ⟨prod x.1 y.1,by simp [norm_prod,x.2,y.2]⟩
  inv x := ⟨adj x.1,by simp [norm_adj,x.2]⟩
  one_mul x := by apply Subtype.ext; change prod ⟨1,0,0⟩ x.1=x.1; ext <;> simp [prod]
  mul_one x := by apply Subtype.ext; change prod x.1 ⟨1,0,0⟩=x.1; ext <;> simp [prod]
  mul_assoc x y z := by apply Subtype.ext; change prod (prod x.1 y.1) z.1=prod x.1 (prod y.1 z.1); ext <;> dsimp [prod] <;> ring
  mul_comm x y := by apply Subtype.ext; change prod x.1 y.1=prod y.1 x.1; ext <;> dsimp [prod] <;> ring
  inv_mul_cancel x := by
    apply Subtype.ext
    change prod (adj x.1) x.1=⟨1,0,0⟩
    have h := x.2
    unfold norm at h
    ext <;> dsimp [prod,adj] <;> first | linear_combination h | ring

def eval {R : Type*} [CommRing R] (t : R) (v : Row m) : R := v.a+v.b*t+v.c*t^2

theorem eval_prod {R : Type*} [CommRing R] {t : R} (ht : t^3=(m:R)) (v w : Row m) :
    eval t (prod v w)=eval t v*eval t w := by
  unfold eval prod
  push_cast
  linear_combination -((v.b:R)*w.c+(v.c:R)*w.b+(v.c:R)*w.c*t)*ht

def ev {R : Type*} [CommRing R] (t : R) (ht : t^3=(m:R)) : U m →* R where
  toFun v := eval t v.1
  map_one' := by change eval t ⟨1,0,0⟩=1; simp [eval]
  map_mul' _ _ := eval_prod ht _ _

theorem ev_zpow {R : Type*} [Field R] (t : R) (ht : t^3=(m:R)) (v : U m) (k : ℤ) :
    ev t ht (v^k)=(ev t ht v)^k := by
  change ((ev t ht).toHomUnits (v^k):R) = _
  rw [map_zpow,Units.val_zpow_eq_zpow_val]
  rfl

noncomputable def theta (m : ℤ) := (m:ℝ)^((3:ℝ)⁻¹)
theorem theta_cube (hm : 1<m) : (theta m)^3=(m:ℝ) := Real.rpow_inv_natCast_pow
  (by exact_mod_cast (show (0:ℤ)≤m by omega)) (by decide : (3:ℕ)≠0)
theorem theta_gt (hm : 1<m) : 1<theta m := (Odd.strictMono_pow (show Odd 3 by decide)).lt_iff_lt.mp
  (by rw [theta_cube hm]; norm_num; exact_mod_cast hm)

private def D (a b c : ℝ) := a^2+b^2+c^2-a*b-a*c-b*c
private theorem D_nonneg (a b c : ℝ) : 0≤D a b c := by
  unfold D; nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]

private theorem norm_real (hm : 1<m) (v : Row m) :
    eval (theta m) v*D v.a (v.b*(theta m)) (v.c*(theta m)^2)=(norm v:ℝ) := by
  unfold eval norm D
  push_cast
  linear_combination ((v.b:ℝ)^3+(v.c:ℝ)^3*((theta m)^3+(m:ℝ))-3*(v.a:ℝ)*v.b*v.c)*(theta_cube hm)

private noncomputable abbrev value (hm : 1<m) : U m →* ℝ := ev (theta m) (theta_cube hm)

private theorem value_positive (hm : 1<m) (v : U m) : 0<value hm v := by
  have h := norm_real hm v.1
  rw [v.2] at h
  have d := D_nonneg (v.1.a:ℝ) (v.1.b*(theta m)) (v.1.c*(theta m)^2)
  change 0<eval (theta m) v.1
  by_contra! bad
  norm_num at h
  linarith [mul_nonpos_of_nonpos_of_nonneg bad d]

/-- On the part of the norm-one surface with real value at least one, each
weighted coefficient differs from one third of that value by at most one. -/
private theorem weighted {a b c : ℝ} (lo : 1≤a+b+c)
    (eq : (a+b+c)*D a b c=1) : |3*a-(a+b+c)|≤2 := by
  have hp := D_nonneg a b c
  have hd : D a b c≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr lo) hp]
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤2)).mp
  rw [sq_abs]
  unfold D at hd
  nlinarith [sq_nonneg (b-c)]

private theorem all_weighted (hm : 1<m) (v : U m) (lo : 1≤value hm v) :
    |3*v.1.a-value hm v|≤2 ∧ |3*(v.1.b*(theta m))-value hm v|≤2 ∧
      |3*(v.1.c*(theta m)^2)-value hm v|≤2 := by
  have h := norm_real hm v.1
  rw [v.2] at h
  norm_num only [Int.cast_one] at h
  change 1≤eval (theta m) v.1 at lo
  change |_ - eval (theta m) v.1|≤_ ∧ |_ - eval (theta m) v.1|≤_ ∧ |_ - eval (theta m) v.1|≤_
  unfold eval at *
  refine ⟨weighted lo h,?_,?_⟩
  · convert weighted (a:=v.1.b*(theta m)) (b:=v.1.a) (c:=v.1.c*(theta m)^2) (by linarith)
        (by unfold D at h ⊢;linear_combination h) using 2; ring
  · convert weighted (a:=v.1.c*(theta m)^2) (b:=v.1.a) (c:=v.1.b*(theta m)) (by linarith)
        (by unfold D at h ⊢;linear_combination h) using 2; ring

private theorem value_eq_one (hm : 1<m) (v : U m) (h : value hm v=1) : v=1 := by
  obtain ⟨_,hb,hc⟩ := all_weighted hm v h.ge
  rw [h] at hb hc
  have t := (theta_gt hm)
  have t2 : 1<(theta m)^2 := by nlinarith [sq_nonneg ((theta m)-1)]
  have zero (w : ℤ) (f : ℝ) (hf : 1<f) (hw : |3*((w:ℝ)*f)-1|≤2) : w=0 := by
    obtain ⟨l,r⟩ := abs_le.mp hw
    by_contra bad
    rcases lt_or_gt_of_ne bad with neg | pos
    · have le : (w:ℝ)≤ -1 := by exact_mod_cast (show w≤ -1 by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr le) (show 0≤f by linarith)]
    · have ge : (1:ℝ)≤w := by exact_mod_cast (show 1≤w by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr ge) (show 0≤f by linarith)]
  have b := zero _ _ t hb
  have c := zero _ _ t2 hc
  change (v.1.a:ℝ)+v.1.b*(theta m)+v.1.c*(theta m)^2=1 at h
  simp [b,c] at h
  apply Subtype.ext
  exact Row.ext h b c

private noncomputable def box (M : ℤ) : Finset (Row m) :=
  let I := Finset.Icc (-M) M
  (I.product (I.product I)).image fun v => ⟨v.1,v.2.1,v.2.2⟩

private theorem mem_box (M : ℤ) (v : Row m) (a : -M≤v.a ∧ v.a≤M)
    (b : -M≤v.b ∧ v.b≤M) (c : -M≤v.c ∧ v.c≤M) : v∈box M := by
  exact Finset.mem_image.mpr ⟨(v.a,v.b,v.c),Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr a,Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr b,Finset.mem_Icc.mpr c⟩⟩,rfl⟩

private theorem in_box (hm : 1<m) (v : U m) (M : ℤ) (lo : 1≤value hm v) (hi : value hm v≤M) :
    v.1∈box (M+2) := by
  obtain ⟨a,b,c⟩ := all_weighted hm v lo
  have bound (w : ℤ) (f : ℝ) (hf : 1≤f) (hw : |3*((w:ℝ)*f)-value hm v|≤2) :
      -(M+2)≤w ∧ w≤M+2 := by
    obtain ⟨l,r⟩ := abs_le.mp hw
    have mp : 0≤(M:ℝ)+2 := by linarith
    have h1 : -((M:ℝ)+2)≤w := le_of_mul_le_mul_right (show -((M:ℝ)+2)*f≤(w:ℝ)*f by
      nlinarith [mul_nonneg mp (sub_nonneg.mpr hf)]) (by linarith : 0<f)
    have h2 : (w:ℝ)≤(M:ℝ)+2 := le_of_mul_le_mul_right (show (w:ℝ)*f≤((M:ℝ)+2)*f by
      nlinarith [mul_nonneg mp (sub_nonneg.mpr hf)]) (by linarith : 0<f)
    exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  have t := (theta_gt hm)
  exact mem_box _ _ (bound _ 1 (by norm_num) (by simpa using a)) (bound _ _ (by linarith) b)
    (bound _ _ (by nlinarith [sq_nonneg ((theta m)-1)]) c)

/-- Every norm-one element of this cubic order is a power of one generator. -/
theorem cyclic (hm : 1<m) (q : U m) (hq : q≠1) : ∃ g : U m, ∀ x : U m, ∃ k : ℤ, g^k=x := by
  classical
  have vq : value hm q≠1 := fun h => hq (value_eq_one hm _ h)
  have large : ∃ w : U m, 1<value hm w := by
    rcases lt_or_gt_of_ne vq with lt|gt
    · refine ⟨q^(-1:ℤ),?_⟩
      rw [ev_zpow,zpow_neg_one]
      exact (one_lt_inv₀ (value_positive hm q)).2 lt
    · exact ⟨q,gt⟩
  obtain ⟨w,hw⟩ := large
  obtain ⟨M,hM⟩ := exists_int_gt (value hm w)
  let set := (box (m:=m) (M+2)).filter (fun v => norm v=1 ∧ 1<eval (theta m) v)
  have wm : w.1∈set := Finset.mem_filter.mpr ⟨in_box hm w M hw.le hM.le,⟨w.2,hw⟩⟩
  obtain ⟨v,vm,minimum⟩ := Finset.exists_min_image set (eval (theta m)) ⟨_,wm⟩
  obtain ⟨_,vn,vg⟩ := Finset.mem_filter.mp vm
  let g : U m := ⟨v,vn⟩
  have hg : 1<value hm g := vg
  have least (b : U m) (b1 : 1<value hm b) : value hm g≤value hm b := by
    by_cases bm : value hm b≤M
    · exact minimum b.1 (Finset.mem_filter.mpr ⟨in_box hm b M b1.le bm,b.2,b1⟩)
    · have mw : value hm g≤value hm w := minimum w.1 wm
      linarith
  refine ⟨g,fun x => ?_⟩
  obtain ⟨k,lo,hi⟩ := exists_mem_Ico_zpow (value_positive hm x) hg
  have p : 0<(value hm g)^k := zpow_pos (value_positive hm g) _
  have hr : value hm (x*g^(-k))= value hm x/(value hm g)^k := by
    rw [map_mul,ev_zpow,zpow_neg,div_eq_mul_inv]
  have rlo : 1≤value hm (x*g^(-k)) := by rw [hr]; exact (one_le_div p).2 lo
  have rhi : value hm (x*g^(-k))<value hm g := by
    rw [zpow_add_one₀ (ne_of_gt (value_positive hm g))] at hi
    rw [hr];apply (div_lt_iff₀ p).2;simpa [mul_comm] using hi
  have r1 : value hm (x*g^(-k))=1 := le_antisymm (by
    by_contra! bad
    exact (not_le_of_gt rhi) (least _ bad)) rlo
  have eq := value_eq_one hm _ r1
  refine ⟨k,?_⟩
  rw [zpow_neg] at eq
  exact (mul_inv_eq_one.mp eq).symm


/-- A noncube reduction of a known unit detects its exponent modulo three.
Any second cubic character vanishing on that unit vanishes on all units. -/
theorem residue_transfer {R S : Type*} [Field R] [Field S] {r : R} {s : S}
    (hr : r^3=(m:R)) (hs : s^3=(m:S)) (hm : 1<m) (e : U m) (k : ℕ)
    (noncube : ∀ b : R, b^3≠ev r hr e)
    (fermat : ∀ b : S, b≠0 → b^(k*3)=1)
    (cube : (ev s hs e)^k=1) (v : U m) : (ev s hs v)^k=1 := by
  have notone : e≠1 := by
    intro h
    exact noncube 1 (by rw [h,map_one,one_pow])
  obtain ⟨g,gen⟩ := cyclic hm e notone
  obtain ⟨j,ej⟩ := gen e
  have j3 : ¬ (3:ℤ)∣j := by
    rintro ⟨l,rfl⟩
    have q := congrArg (ev r hr) ej
    rw [ev_zpow,mul_comm,zpow_mul] at q
    exact noncube ((ev r hr g)^l) (by simpa using q)
  let f := (ev s hs).toHomUnits
  let c := (f g)^k
  have c3 : c^3=1 := by
    dsimp [c]
    rw [←pow_mul]
    apply Units.ext
    exact fermat _ (f g).ne_zero
  have cj : c^j=1 := by
    change ((f g)^k)^j=1
    calc
      _ = ((f g)^j)^k := by
        rw [←zpow_natCast,←zpow_natCast,←zpow_mul,←zpow_mul,mul_comm]
      _ = 1 := by rw [←map_zpow,ej]; apply Units.ext; exact cube
  have d := orderOf_dvd_of_pow_eq_one c3
  have dj := orderOf_dvd_iff_zpow_eq_one.mpr cj
  have ord := (Nat.dvd_prime (by decide : Nat.Prime 3)).1 d
  have one : c=1 := orderOf_eq_one_iff.mp (ord.resolve_right (fun bad => j3 (by simpa [bad] using dj)))
  obtain ⟨i,rfl⟩ := gen v
  have vg : (f (g^i))^k=1 := by
    rw [map_zpow]
    calc
      _ = ((f g)^k)^i := by
        rw [←zpow_natCast,←zpow_natCast,←zpow_mul,←zpow_mul,mul_comm]
      _ = 1 := by change c^i=1; rw [one,one_zpow]
  exact congrArg Units.val vg

private def scale (q : ℤ) (v : Row m) : Row m := ⟨q*v.a,q*v.b,q*v.c⟩
private theorem norm_scale (q : ℤ) (v : Row m) : norm (scale q v)=q^3*norm v := by
  unfold scale norm;ring

private theorem eval_scale {R : Type*} [CommRing R] (q : ℤ) (t : R) (v : Row m) :
    eval t (scale q v)=(q:R)*eval t v := by unfold scale eval;push_cast;ring

/-- Divisibility of 3z by the target makes the cube of z+uθ divided by the
target integral. A nontrivial cubic character of the target then obstructs
the proposed integral point. -/
theorem binomial {S : Type*} [Field S] (s : S) (hs : s^3=(m:S)) (k : ℕ)
    {n : ℤ} (nn : n≠0) (units : ∀ v : U m, (ev s hs v)^k=1)
    (bad : ∀ b c : S, c^k=1 → b*b*b≠(n:S)*c)
    (z u : ℤ) (hz : n∣3*z) : z^3+m*u^3≠n := by
  intro h
  obtain ⟨l,hl⟩ := hz
  let q : Row m := ⟨z,u,0⟩
  let a : Row m := ⟨1,z*l*u,l*u^2⟩
  have nq : norm q=n := by simpa [q,norm] using h
  have eq : prod (prod q q) q=scale n a := by
    ext <;> dsimp [prod,q,scale,a]
    · linear_combination h
    · linear_combination z*u*hl
    · linear_combination u^2*hl
  have N := congrArg norm eq
  rw [norm_prod,norm_prod,nq,norm_scale] at N
  have eqn : n^3*1=n^3*norm a := by linear_combination N
  have na : norm a=1 := (mul_left_cancel₀ (pow_ne_zero _ nn) eqn).symm
  have unit := units (⟨a,na⟩:U m)
  change (eval s a)^k=1 at unit
  have eqq := congrArg (eval s) eq
  rw [eval_prod hs,eval_prod hs,eval_scale] at eqq
  exact bad _ _ unit eqq

end ThreeCubesResearch.Residual646Criterion
