import SquarefreeCubicParameters
import Mathlib.Data.Fintype.Pigeonhole
import SquarefreeCubicSpacing
import SquarefreeCubicSieveBounds
import Mathlib.Algebra.Order.Floor.Div

/-! Bounds for translated cosets of the index-p lattice x ≡ r y (mod p). -/
namespace ThreeCubesResearch.SquarefreeCubicSlopeLattices

open Finset PrimeDenominatorForms

/-- Residue class of an integer vector in the lattice quotient. -/
def residue {p : ℕ} (r : ZMod p) (a : ℤ × ℤ) : ZMod p := a.1-r*a.2

def grid (x y : ℤ) (width : ℕ) : Finset (ℤ × ℤ) :=
  Ico x (x+width) ×ˢ Ico y (y+width)

def fiber {p : ℕ} (r s : ZMod p) (x y : ℤ) (width : ℕ) :=
  (grid x y width).filter fun a => residue r a=s

private theorem grid_card (x y : ℤ) (width : ℕ) : (grid x y width).card=width^2 := by
  simp [grid, Int.card_Ico, pow_two]

private theorem res_add {p : ℕ} (r : ZMod p) (v w : ℤ × ℤ) :
    residue r (v+w)=residue r v+residue r w := by
  simp [residue]; ring

private theorem res_sub {p : ℕ} (r : ZMod p) (v w : ℤ × ℤ) :
    residue r (v-w)=residue r v-residue r w := by
  simp [residue]; ring

/-- Bounded representatives of all cosets give sharp area sandwiches
by translating the individual integer points. No measurability is needed. -/
theorem coset_count_sandwich {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α]
    {R : ℕ} (q : ℤ × ℤ →+ α) (s : α)
    (reps : α → ℤ × ℤ) (hr : ∀ a, q (reps a)=a)
    (hx : ∀ a, |(reps a).1|≤(R:ℤ)) (hy : ∀ a, |(reps a).2|≤(R:ℤ))
    (x y : ℤ) (width : ℕ) :
    (width-2*R)^2 ≤ Fintype.card α*((grid x y width).filter fun v => q v=s).card ∧
      Fintype.card α*((grid x y width).filter fun v => q v=s).card ≤ (width+2*R)^2 := by
  classical
  let inner := grid (x+R) (y+R) (width-2*R)
  let outer := grid (x-R) (y-R) (width+2*R)
  let pairs := univ (α:=α) ×ˢ ((grid x y width).filter fun v => q v=s)
  have cp : pairs.card=Fintype.card α*((grid x y width).filter fun v => q v=s).card := by simp [pairs]
  have low : inner.card ≤ pairs.card := by
    let idx (v : ℤ × ℤ) := q v-s
    let f (v : ℤ × ℤ) := (idx v,v-reps (idx v))
    apply card_le_card_of_injOn f
    · intro v hv
      obtain ⟨⟨lx,ux⟩,⟨ly,uy⟩⟩ := (by simpa [inner,grid] using hv :
        (x+R≤v.1 ∧ v.1<x+R+↑(width-2*R)) ∧ (y+R≤v.2 ∧ v.2<y+R+↑(width-2*R)))
      have xb := abs_le.mp (hx (idx v))
      have yb := abs_le.mp (hy (idx v))
      have le : 2*R≤width := by omega
      have res : q (v-reps (idx v))=s := by rw [map_sub,hr]; dsimp [idx]; abel
      change (idx v,v-reps (idx v))∈pairs
      simp only [pairs,mem_product,mem_univ,true_and,mem_filter,grid,mem_Ico,
        Prod.fst_sub,Prod.snd_sub]
      exact ⟨⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,res⟩
    · intro v _ w _ h
      have hi : idx v=idx w := congrArg Prod.fst h
      have hs : v-reps (idx v)=w-reps (idx w) := congrArg Prod.snd h
      rw [hi] at hs
      exact sub_left_inj.mp hs
  have up : pairs.card ≤ outer.card := by
    let f (z : α × (ℤ × ℤ)) := z.2+reps z.1
    apply card_le_card_of_injOn f
    · rintro ⟨a,v⟩ hv
      obtain ⟨hpos,_⟩ := mem_filter.mp (mem_product.mp hv).2
      obtain ⟨⟨lx,ux⟩,⟨ly,uy⟩⟩ := (by simpa [grid] using hpos :
        (x≤v.1 ∧ v.1<x+width) ∧ (y≤v.2 ∧ v.2<y+width))
      have xb := abs_le.mp (hx a)
      have yb := abs_le.mp (hy a)
      change v+reps a∈outer
      simp only [outer,grid,mem_product,mem_Ico,Prod.fst_add,Prod.snd_add]
      exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩
    · rintro ⟨a,v⟩ ha ⟨b,w⟩ hb h
      have hv := (mem_filter.mp (mem_product.mp ha).2).2
      have hw := (mem_filter.mp (mem_product.mp hb).2).2
      change v+reps a=w+reps b at h
      have hr' := congrArg (q) h
      rw [map_add,map_add,hr,hr,hv,hw] at hr'
      have ab := add_left_cancel hr'
      subst b
      exact Prod.ext rfl (add_right_cancel h)
  rw [cp,grid_card] at low
  rw [cp,grid_card] at up
  exact ⟨low,up⟩

/-- Bounded representatives of the p cosets give sharp area sandwiches
by translating the individual integer points. No measurability is needed. -/
theorem count_sandwich {p R : ℕ} [NeZero p] (r s : ZMod p)
    (reps : ZMod p → ℤ × ℤ) (hr : ∀ a, residue r (reps a)=a)
    (hx : ∀ a, |(reps a).1|≤(R:ℤ)) (hy : ∀ a, |(reps a).2|≤(R:ℤ))
    (x y : ℤ) (width : ℕ) :
    (width-2*R)^2 ≤ p*(fiber r s x y width).card ∧
      p*(fiber r s x y width).card ≤ (width+2*R)^2 := by
  let q : ℤ × ℤ →+ ZMod p :=
    { toFun := residue r, map_zero' := by simp [residue], map_add' := res_add r }
  simpa [fiber,q,ZMod.card] using coset_count_sandwich q s reps hr hx hy x y width

private theorem small_det_dominant {a b : ℤ} (ha : a≠0) (dom : |b|≤|a|)
    (cop : IsCoprime a b) (k : ℤ) :
    ∃ x y : ℤ, a*y-b*x=k ∧ |a| * |x|≤|a|^2+|k| ∧ |a| * |y|≤|a|^2+|k| := by
  obtain ⟨s,t,be⟩ := cop
  let x0 := -k*t
  let x := x0%a
  let y := k*s-b*(x0/a)
  have eqn : a*y-b*x=k := by
    dsimp [x,y]
    have he := Int.emod_add_mul_ediv x0 a
    dsimp [x0] at he ⊢
    linear_combination k*be-b*he
  have xb : |x|≤|a| := by
    rw [abs_of_nonneg (Int.emod_nonneg _ ha)]
    exact (Int.emod_lt_abs _ ha).le
  refine ⟨x,y,eqn,?_,?_⟩
  · calc
      |a| * |x| ≤ |a| * |a| := mul_le_mul_of_nonneg_left xb (abs_nonneg _)
      _ ≤ _ := by nlinarith [abs_nonneg k]
  · calc
      |a| * |y| = |a*y| := (abs_mul ..).symm
      _ = |k+b*x| := by rw [show a*y=k+b*x by linarith [eqn]]
      _ ≤ |k|+|b*x| := abs_add_le ..
      _ ≤ |a|^2+|k| := by rw [abs_mul]; nlinarith [mul_le_mul dom xb (abs_nonneg x) (abs_nonneg a)]

/-- Uniform small solutions of an inhomogeneous primitive determinant equation. -/
theorem small_det {a b : ℤ} (cop : IsCoprime a b) (k : ℤ)
    (hpos : 0 < max |a| |b|) :
    ∃ x y : ℤ, a*y-b*x=k ∧
      max |a| |b| * |x|≤(max |a| |b|)^2+|k| ∧ max |a| |b| * |y|≤(max |a| |b|)^2+|k| := by
  rcases le_total |b| |a| with h|h
  · rw [max_eq_left h] at hpos ⊢
    exact small_det_dominant (abs_pos.mp hpos) h cop k
  · rw [max_eq_right h] at hpos ⊢
    obtain ⟨y,x,eqn,hy,hx⟩ := small_det_dominant (abs_pos.mp hpos) h cop.symm (-k)
    exact ⟨x,y,by linarith,by simpa using hx,by simpa using hy⟩

private theorem short_vector {p : ℕ} [Fact p.Prime] (r : ZMod p) :
    ∃ u v : ℤ, (u≠0 ∨ v≠0) ∧ u.natAbs≤p.sqrt ∧ v.natAbs≤p.sqrt ∧ (u:ZMod p)=r*v := by
  let f (x : Fin (p.sqrt+1) × Fin (p.sqrt+1)) : ZMod p := x.1.val-r*x.2.val
  have hc : Fintype.card (ZMod p)<Fintype.card (Fin (p.sqrt+1) × Fin (p.sqrt+1)) := by
    simpa [ZMod.card,pow_two] using Nat.lt_succ_sqrt' p
  obtain ⟨i,j,ne,eqn⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  let u : ℤ := (i.1.val:ℤ)-j.1.val
  let v : ℤ := (i.2.val:ℤ)-j.2.val
  have io := i.1.isLt
  have jo := j.1.isLt
  have it := i.2.isLt
  have jt := j.2.isLt
  refine ⟨u,v,?_,?_,?_,?_⟩
  · by_contra! z
    apply ne
    apply Prod.ext <;> apply Fin.ext <;> dsimp [u,v] at z <;> omega
  · dsimp [u]; omega
  · dsimp [v]; omega
  · dsimp [f] at eqn
    dsimp [u,v]; push_cast; linear_combination eqn

/-- A primitive representative of a short nonzero lattice vector. -/
theorem primitive_short_vector {p : ℕ} [Fact p.Prime] (r : ZMod p) :
    ∃ a b : ℤ, IsCoprime a b ∧ 0 < max a.natAbs b.natAbs ∧
      max a.natAbs b.natAbs≤p.sqrt ∧ (a:ZMod p)=r*b := by
  obtain ⟨u,v,nz,hu,hv,hres⟩ := short_vector r
  let g := u.gcd v
  have gp : 0<g := by
    rcases nz with h|h
    · exact Int.gcd_pos_of_ne_zero_left v h
    · exact Int.gcd_pos_of_ne_zero_right u h
  have small : g<p := by
    have hp : p.Prime := Fact.out
    apply lt_of_le_of_lt _ (Nat.sqrt_lt_self hp.one_lt)
    rcases nz with h|h
    · exact (Nat.le_of_dvd (Int.natAbs_pos.mpr h) (Nat.gcd_dvd_left ..)).trans hu
    · exact (Nat.le_of_dvd (Int.natAbs_pos.mpr h) (Nat.gcd_dvd_right ..)).trans hv
  obtain ⟨a,b,hg,ea,eb⟩ := Int.exists_gcd_one gp
  change u = a * (g:ℤ) at ea
  change v = b * (g:ℤ) at eb
  have au : u.natAbs=a.natAbs*g := by simpa [Int.natAbs_mul] using congrArg Int.natAbs ea
  have bv : v.natAbs=b.natAbs*g := by simpa [Int.natAbs_mul] using congrArg Int.natAbs eb
  have dz : (g:ZMod p)≠0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt gp small
  refine ⟨a,b,Int.isCoprime_iff_gcd_eq_one.mpr hg,?_,?_,?_⟩
  · rcases nz with h|h
    · exact lt_of_lt_of_le (Int.natAbs_pos.mpr (fun z => h (ea.trans (by simp [z])))) (le_max_left ..)
    · exact lt_of_lt_of_le (Int.natAbs_pos.mpr (fun z => h (eb.trans (by simp [z])))) (le_max_right ..)
  · exact max_le (le_trans (Nat.le_mul_of_pos_right _ gp) (au ▸ hu))
      (le_trans (Nat.le_mul_of_pos_right _ gp) (bv ▸ hv))
  · apply mul_right_cancel₀ dz
    rw [ea,eb] at hres
    push_cast at hres
    simpa [mul_assoc] using hres

private theorem integer_bound (a b c d x y : ℤ) (H : ℕ)
    (hx : x.natAbs≤H) (hy : y.natAbs≤H) :
    (form a b c d x y).natAbs ≤ (a.natAbs+b.natAbs+c.natAbs+d.natAbs)*H^3 := by
  unfold form
  calc
    _ ≤ (((a*x^3).natAbs+(b*x^2*y).natAbs)+(c*x*y^2).natAbs)+(d*y^3).natAbs := by
      apply (Int.natAbs_add_le ..).trans
      apply Nat.add_le_add_right
      apply (Int.natAbs_add_le ..).trans
      apply Nat.add_le_add_right
      exact Int.natAbs_add_le ..
    _ ≤ a.natAbs*H^3+b.natAbs*H^2*H+c.natAbs*H*H^2+d.natAbs*H^3 := by
      simp only [Int.natAbs_mul,Int.natAbs_pow]; gcongr
    _ = _ := by ring

/-- The determinant-p lattice contains no nonzero vector shorter (in sup norm)
than (p divided by the coefficient norm) to the one-third power. -/
theorem shortest_lower {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    {p : ℕ} [Fact p.Prime] {r : ZMod p}
    (root : (a:ZMod p)*r^3+b*r^2+c*r+d=0) {x y : ℤ}
    (nonzero : x≠0 ∨ y≠0) (res : (x:ZMod p)=r*y) :
    p≤(a.natAbs+b.natAbs+c.natAbs+d.natAbs)*(max x.natAbs y.natAbs)^3 := by
  have val_ne : form a b c d x y≠0 := by
    by_cases hy : y=0
    · have xx : x≠0 := nonzero.resolve_right (not_not.mpr hy)
      simp [form,hy,ha,xx]
    · exact SquarefreeCubicParameters.integer_value_ne_zero ha irr x y hy
  have dv : (p:ℤ)∣form a b c d x y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    unfold form; push_cast; rw [res]
    linear_combination (y:ZMod p)^3*root
  have natdv : p ∣ (form a b c d x y).natAbs := by simpa using (Int.natAbs_dvd_natAbs.mpr dv)
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr val_ne) natdv).trans
    (integer_bound _ _ _ _ _ _ _ (le_max_left ..) (le_max_right ..))

private theorem short_vector_y_unit {p : ℕ} [Fact p.Prime] (r : ZMod p) {u v : ℤ}
    (cop : IsCoprime u v) (hr : (u:ZMod p)=r*v) : (v:ZMod p)≠0 := by
  intro v0
  have u0 : (u:ZMod p)=0 := by rw [hr,v0,mul_zero]
  obtain ⟨i,j,be⟩ := cop
  have bezout := congrArg (Int.castRingHom (ZMod p)) be
  simp [u0,v0] at bezout

/-- A primitive vector of height H supplies representatives of radius H+p/H.
This version accommodates larger-than-usual shortest vectors on individual slopes. -/
theorem reps_of_vector {p : ℕ} [Fact p.Prime] (r : ZMod p) {u v : ℤ}
    (cop : IsCoprime u v) (hr : (u:ZMod p)=r*v) (hpos : 0 < max u.natAbs v.natAbs) :
    let H := max u.natAbs v.natAbs
    let R := H+p/H
    ∀ s : ZMod p, ∃ t : ℤ × ℤ, residue r t=s ∧ |t.1|≤(R:ℤ) ∧ |t.2|≤(R:ℤ) := by
  let H := max u.natAbs v.natAbs
  let R := H+p/H
  have vunit := short_vector_y_unit r cop hr
  change ∀ s : ZMod p, ∃ t : ℤ × ℤ, residue r t=s ∧ |t.1|≤(R:ℤ) ∧ |t.2|≤(R:ℤ)
  intro s
  let k : ℤ := (-((v:ZMod p)*s)).val
  have hk : (k:ZMod p)= -(v*s) := by simp [k]
  have kp : |k|≤(p:ℤ) := by
    dsimp [k]; rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (ZMod.val_lt _).le
  have hh : max |u| |v|=(H:ℤ) := by simp [H]
  obtain ⟨x,y,eqn,hx,hy⟩ := small_det cop k (by rw [hh]; exact_mod_cast hpos)
  have bounded (z : ℤ) (hb : max |u| |v| * |z|≤(max |u| |v|)^2+|k|) : |z|≤(R:ℤ) := by
    rw [hh] at hb
    have hz : H*z.natAbs≤H^2+p := by
      exact_mod_cast (show (H:ℤ)*(z.natAbs:ℤ)≤(H:ℤ)^2+(p:ℤ) by simpa using hb.trans (by linarith : (H:ℤ)^2 + |k| ≤ (H:ℤ)^2 + p))
    have hdiv : z.natAbs≤(H^2+p)/H := (Nat.le_div_iff_mul_le hpos).mpr (by simpa [mul_comm] using hz)
    have hradius : (H^2+p)/H=R := by simpa [R,pow_two] using Nat.mul_add_div (show 0<H from hpos) H p
    rw [hradius] at hdiv
    simpa only [Int.natCast_natAbs] using (show (z.natAbs:ℤ)≤(R:ℤ) by exact_mod_cast hdiv)
  refine ⟨(x,y),?_,bounded x hx,bounded y hy⟩
  have detp := congrArg (Int.castRingHom (ZMod p)) eqn
  simp only [map_sub,map_mul,Int.coe_castRingHom] at detp
  rw [hr,hk] at detp
  apply mul_left_cancel₀ vunit
  dsimp [residue]
  linear_combination -detp

/-- Cubing the radius expresses the p^(2/3) bound using only natural arithmetic. -/
theorem bounded_reps {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    {p : ℕ} [Fact p.Prime] (r : ZMod p)
    (root : (a:ZMod p)*r^3+b*r^2+c*r+d=0) :
    ∃ R : ℕ, R^3 ≤ 8*(a.natAbs+b.natAbs+c.natAbs+d.natAbs)*p^2 ∧
      ∀ s : ZMod p, ∃ t : ℤ × ℤ, residue r t=s ∧ |t.1|≤(R:ℤ) ∧ |t.2|≤(R:ℤ) := by
  obtain ⟨u,v,cop,hpos,hsqrt,hr⟩ := primitive_short_vector r
  let H := max u.natAbs v.natAbs
  let C := a.natAbs+b.natAbs+c.natAbs+d.natAbs
  have hp : 0<p := (Fact.out : p.Prime).pos
  have vunit := short_vector_y_unit r cop hr
  have vne : v≠0 := by intro z; simp [z] at vunit
  have hlow : p≤C*H^3 := shortest_lower ha irr root (Or.inr vne) hr
  have hsq : H*H≤p := (Nat.mul_le_mul hsqrt hsqrt).trans (Nat.sqrt_le p)
  have hd : H≤p/H := (Nat.le_div_iff_mul_le hpos).mpr hsq
  let R := H+p/H
  refine ⟨R,?_,?_⟩
  · have ratio := Nat.div_mul_le_self p H
    have h3 : (p/H)^3*H^3≤p^3 := by rw [←mul_pow]; gcongr
    have hR : R≤2*(p/H) := by dsimp [R]; omega
    have hmid : (p/H)^3*p ≤ C*p^3 := calc
      _ ≤ (p/H)^3*(C*H^3) := Nat.mul_le_mul_left _ hlow
      _ = C*((p/H)^3*H^3) := by ring
      _ ≤ C*p^3 := Nat.mul_le_mul_left _ h3
    have hmid' : (p/H)^3≤C*p^2 := by
      apply (Nat.le_of_mul_le_mul_right · hp)
      convert hmid using 1; ring
    calc
      _ ≤ (2*(p/H))^3 := by gcongr
      _ = 8*(p/H)^3 := by ring
      _ ≤ _ := by dsimp [C] at hmid'; nlinarith only [hmid']
  · exact reps_of_vector r cop hr hpos

/-- The same fixed radius works for all shifted squares and every residue class. -/
theorem slope_count {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    {p : ℕ} [Fact p.Prime] (r : ZMod p) (root : (a:ZMod p)*r^3+b*r^2+c*r+d=0) :
    ∃ R : ℕ, R^3 ≤ 8*(a.natAbs+b.natAbs+c.natAbs+d.natAbs)*p^2 ∧
      ∀ (s : ZMod p) (x y : ℤ) (W : ℕ),
      (W-2*R)^2 ≤ p*(fiber r s x y W).card ∧ p*(fiber r s x y W).card ≤ (W+2*R)^2 := by
  classical
  obtain ⟨R,hR,h⟩ := bounded_reps ha irr r root
  choose rep hr hx hy using h
  exact ⟨R,hR,fun s x y W => count_sandwich r s rep hr hx hy x y W⟩

/-- A fixed scalar congruence on each coordinate is itself a translated slope fiber
in the integer grid of its two progression parameters. -/
theorem affine_fiber {p : ℕ} [Fact p.Prime] (r : ZMod p) (m a b x y : ℤ)
    (hm : (m:ZMod p)≠0) (W : ℕ) :
    ((grid x y W).filter fun z => residue r (a+m*z.1,b+m*z.2)=0) =
    fiber r ((r*b-a)/(m:ZMod p)) x y W := by
  ext z
  simp only [fiber, mem_filter, and_congr_right_iff]
  intro _
  dsimp [residue]
  push_cast
  rw [eq_div_iff hm]
  constructor <;> intro h <;> linear_combination h

/-- Points before removing their common divisor. -/
def gcdLayer {p : ℕ} (r : ZMod p) (X g : ℕ) :=
  (SquarefreeCubicSpacing.box X).filter fun z =>
    z.1.gcd z.2 = g ∧ (z.1:ZMod p)=r*z.2

private theorem gcd_layer_data {p X g : ℕ} [Fact p.Prime] {r : ZMod p}
    (hg : 0 < g) (hgp : g < p) {z : ℕ × ℕ} (hz : z ∈ gcdLayer r X g) :
    g*(z.1/g)=z.1 ∧ g*(z.2/g)=z.2 ∧
    (z.1/g,z.2/g) ∈ (SquarefreeCubicSpacing.box (X ⌈/⌉ g)).filter
      (fun a => a.1.Coprime a.2 ∧ (a.1:ZMod p)=r*a.2) := by
  obtain ⟨hz,hgcd,hr⟩ := mem_filter.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  obtain ⟨lx,ux⟩ := mem_Ico.mp hx
  obtain ⟨ly,uy⟩ := mem_Ico.mp hy
  have dx : g*(z.1/g)=z.1 := Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_left ..)
  have dy : g*(z.2/g)=z.2 := Nat.mul_div_cancel' (hgcd ▸ Nat.gcd_dvd_right ..)
  have hceil : X≤g*(X ⌈/⌉ g) := (ceilDiv_le_iff_le_mul hg).mp le_rfl
  have inside (a : ℕ) (l : X≤a) (u : a<2*X) (da : g*(a/g)=a) :
      a/g ∈ Ico (X ⌈/⌉ g) (2*(X ⌈/⌉ g)) := by
    refine mem_Ico.mpr ⟨(ceilDiv_le_iff_le_mul hg).mpr (l.trans_eq da.symm),?_⟩
    apply (Nat.mul_lt_mul_left hg).mp
    calc
      g*(a/g) = a := da
      _ < 2*X := u
      _ ≤ 2*(g*(X ⌈/⌉ g)) := Nat.mul_le_mul_left _ hceil
      _ = _ := by ring
  refine ⟨dx,dy,mem_filter.mpr ⟨mem_product.mpr ⟨inside _ lx ux dx,inside _ ly uy dy⟩,?_,?_⟩⟩
  · change (z.1/g).Coprime (z.2/g)
    rw [←hgcd]
    exact Nat.coprime_div_gcd_div_gcd (hgcd.trans_gt hg)
  · have unit : (g:ZMod p)≠0 := fun h =>
      Nat.not_dvd_of_pos_of_lt hg hgp ((ZMod.natCast_eq_zero_iff ..).mp h)
    apply mul_left_cancel₀ unit
    calc
      (g:ZMod p)*↑(z.1/g) = (z.1:ZMod p) := by rw [←Nat.cast_mul,dx]
      _ = r*z.2 := hr
      _ = r*((g:ZMod p)*↑(z.2/g)) := by rw [←Nat.cast_mul,dy]
      _ = _ := by ring

/-- Determinant spacing applied after division by the exact common divisor. -/
theorem gcd_layer_count {p X g : ℕ} [Fact p.Prime] (r : ZMod p)
    (hX : 0 < X) (hg : 0 < g) (hgp : g < p) :
    (gcdLayer r X g).card ≤ 8*(X ⌈/⌉ g)^2/p+1 := by
  have hceil : X ≤ g*(X ⌈/⌉ g) := (ceilDiv_le_iff_le_mul hg).mp le_rfl
  have pos : 0 < X ⌈/⌉ g := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    simp_all
  apply le_trans _ (SquarefreeCubicSpacing.count_class _ p pos (Fact.out : p.Prime).pos r)
  apply card_le_card_of_injOn (fun z : ℕ × ℕ => (z.1/g,z.2/g))
  · exact fun z hz => (gcd_layer_data hg hgp hz).2.2
  · rintro z hz w hw h
    obtain ⟨zx,zy,_⟩ := gcd_layer_data hg hgp hz
    obtain ⟨wx,wy,_⟩ := gcd_layer_data hg hgp hw
    exact Prod.ext (zx.symm.trans <| (congrArg (fun t : ℕ × ℕ => g*t.1) h).trans wx)
      (zy.symm.trans <| (congrArg (fun t : ℕ × ℕ => g*t.2) h).trans wy)

/-- An occupied gcd layer cuts off at g³p ≤ 8 ||F||₁X³. -/
theorem gcd_layer_cutoff {a b c d : ℤ} (ha : a ≠ 0) (irr : Irreducible (polynomial a b c d))
    {p X g : ℕ} [Fact p.Prime] {r : ZMod p} (root : (a:ZMod p)*r^3+b*r^2+c*r+d=0)
    (_hX : 0 < X) (hg : 0 < g) (hgp : g < p) (occ : (gcdLayer r X g).Nonempty) :
    g^3*p ≤ 8*(a.natAbs+b.natAbs+c.natAbs+d.natAbs)*X^3 := by
  obtain ⟨z,hz⟩ := occ
  obtain ⟨zx,zy,hprim⟩ := gcd_layer_data hg hgp hz
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hz).1
  obtain ⟨lx,ux⟩ := mem_Ico.mp hx
  obtain ⟨ly,uy⟩ := mem_Ico.mp hy
  have zn : 0 < z.2/g := by
    by_contra! hn
    have hh := Nat.eq_zero_of_le_zero hn
    rw [hh,mul_zero] at zy
    omega
  have hr := (mem_filter.mp hprim).2.2
  have lo := shortest_lower ha irr root (x:=(z.1/g:ℕ)) (y:=(z.2/g:ℕ))
    (Or.inr (by exact_mod_cast zn.ne')) (by simpa only [Int.cast_natCast] using hr)
  simp only [Int.natAbs_natCast] at lo
  let C := a.natAbs+b.natAbs+c.natAbs+d.natAbs
  have hi : g*max (z.1/g) (z.2/g) ≤ 2*X := by
    rcases le_total (z.1/g) (z.2/g) with h|h
    · rw [max_eq_right h,zy]; exact uy.le
    · rw [max_eq_left h,zx]; exact ux.le
  calc
    g^3*p ≤ g^3*(C*(max (z.1/g) (z.2/g))^3) := Nat.mul_le_mul_left _ lo
    _ = C*(g*max (z.1/g) (z.2/g))^3 := by ring
    _ ≤ C*(2*X)^3 := by gcongr
    _ = _ := by dsimp [C]; ring

/-- Number of points in the slope whose coordinate gcd exceeds B. -/
def gcdTail {p : ℕ} (r : ZMod p) (X B : ℕ) :=
  (SquarefreeCubicSpacing.box X).filter fun z =>
    B < z.1.gcd z.2 ∧ (z.1:ZMod p)=r*z.2

/-- With G above all possible gcd layers, the primitive tail costs at most
G plus 72 X²/(p B). All divisions in this theorem are natural-number floors. -/
theorem gcd_tail_count {a b c d : ℤ} (ha : a ≠ 0) (irr : Irreducible (polynomial a b c d))
    {p X B G : ℕ} [Fact p.Prime] {r : ZMod p} (root : (a:ZMod p)*r^3+b*r^2+c*r+d=0)
    (hX : 0 < X) (hB : 0 < B) (hXp : 2*X < p) (hG : G ≤ 2*X)
    (cut : 8*(a.natAbs+b.natAbs+c.natAbs+d.natAbs)*X^3 < (G+1)^3*p) :
    (gcdTail r X B).card ≤ G + (72*X^2/p)/B := by
  classical
  let L (k : ℕ) := gcdLayer r X (k+1)
  have sub : gcdTail r X B ⊆ (Ico B G).biUnion L := by
    intro z hz
    obtain ⟨box,large,hr⟩ := mem_filter.mp hz
    let g := z.1.gcd z.2
    have pos : 0 < g := by change 0 < z.1.gcd z.2; omega
    have hx := mem_Ico.mp (mem_product.mp box).1
    have gp : g < p := (Nat.le_of_dvd (hX.trans_le hx.1) (Nat.gcd_dvd_left ..)).trans_lt
      (hx.2.trans hXp)
    have hl : z ∈ gcdLayer r X g := mem_filter.mpr ⟨box,rfl,hr⟩
    have hc := gcd_layer_cutoff ha irr root hX pos gp ⟨z,hl⟩
    have gmax : g ≤ G := by
      by_contra! ng
      have lc : (G+1)^3*p ≤ g^3*p := by gcongr; omega
      omega
    have gs : g-1+1=g := by omega
    exact mem_biUnion.mpr ⟨g-1, mem_Ico.mpr ⟨by change B≤z.1.gcd z.2-1; omega,by omega⟩,
      by simpa only [L,gs] using hl⟩
  have cb (k : ℕ) (hk : k∈ Ico B G) :
      (L k).card ≤ 1 + (72*X^2/p)/(k+1)^2 := by
    let g := k+1
    have hg : 0<g := Nat.succ_pos k
    have gx : g ≤ 2*X := (Nat.succ_le_of_lt (mem_Ico.mp hk).2).trans hG
    have hh := gcd_layer_count r hX hg (gx.trans_lt hXp)
    have rel : g*(X ⌈/⌉ g) ≤ 3*X := calc
      _ = ((X+g-1)/g)*g := by rw [Nat.ceilDiv_eq_add_pred_div,Nat.mul_comm]
      _ ≤ X+g-1 := Nat.div_mul_le_self ..
      _ ≤ 3*X := by omega
    have hs : 8*(X ⌈/⌉ g)^2*g^2 ≤ 72*X^2 := calc
      _ = 8*(g*(X ⌈/⌉ g))^2 := by ring
      _ ≤ 8*(3*X)^2 := by gcongr
      _ = _ := by ring
    have pp := (Fact.out : p.Prime).pos
    apply hh.trans
    rw [Nat.add_comm]
    apply Nat.add_le_add_left
    apply (Nat.le_div_iff_mul_le (pow_pos hg 2)).mpr
    apply (Nat.le_div_iff_mul_le pp).mpr
    calc
      ((8*(X ⌈/⌉ g)^2/p)*g^2)*p = ((8*(X ⌈/⌉ g)^2/p)*p)*g^2 := by ring
      _ ≤ (8*(X ⌈/⌉ g)^2)*g^2 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
      _ ≤ _ := hs
  calc
    _ ≤ ((Ico B G).biUnion L).card := card_le_card sub
    _ ≤ ∑ k ∈ Ico B G, (L k).card := card_biUnion_le
    _ ≤ ∑ k ∈ Ico B G, (1 + (72*X^2/p)/(k+1)^2) := sum_le_sum cb
    _ = G-B + ∑ k ∈ Ico B G, (72*X^2/p)/(k+1)^2 := by rw [sum_add_distrib]; simp
    _ ≤ _ := Nat.add_le_add (Nat.sub_le ..) (SquarefreeCubicSieveBounds.sum_inv_sq _ _ _ hB)

/-- The congruences on both coordinates and the slope, taken together. -/
def progressionMap (m : ℕ) {p : ℕ} (r : ZMod p) :
    ℤ × ℤ →+ (ZMod m × ZMod m) × ZMod p where
  toFun v := ((v.1,v.2),residue r v)
  map_zero' := by simp [residue]
  map_add' := by intro v w; simp [res_add]

/-- Bounded representatives for the joint congruence system. The dependence
on m is explicit even when the sieve modulus varies with the prime. -/
theorem progression_reps {p R m : ℕ} [Fact p.Prime] [NeZero m]
    (r : ZMod p) (hm : (m:ZMod p)≠0)
    (reps : ∀ s : ZMod p, ∃ t : ℤ × ℤ, residue r t=s ∧ |t.1|≤(R:ℤ) ∧ |t.2|≤(R:ℤ)) :
    ∀ s, ∃ t : ℤ × ℤ, progressionMap m r t=s ∧
    |t.1|≤(m*(R+1):ℕ) ∧ |t.2|≤(m*(R+1):ℕ) := by
  rintro ⟨⟨a,b⟩,s⟩
  let i : ℤ := a.val
  let j : ℤ := b.val
  obtain ⟨t,hr,hx,hy⟩ := reps ((s-i+r*j)/(m:ZMod p))
  have eqn := (eq_div_iff hm).mp hr
  dsimp [residue] at eqn
  refine ⟨(i+m*t.1,j+m*t.2),?_,?_,?_⟩
  · apply Prod.ext
    · apply Prod.ext <;> simp [progressionMap,i,j]
    · change residue r (i+m*t.1,j+m*t.2) = s
      unfold residue; push_cast; linear_combination eqn
  · change |i+(m:ℤ)*t.1| ≤ _
    calc
      _ ≤ |i|+(m:ℤ)*|t.1| := by simpa [abs_mul] using abs_add_le i ((m:ℤ)*t.1)
      _ ≤ (m:ℤ)+(m:ℤ)*R := by
        apply add_le_add _ (mul_le_mul_of_nonneg_left hx (by positivity))
        dsimp [i]; rw [abs_of_nonneg (by positivity)]
        exact_mod_cast (ZMod.val_lt a).le
      _ = _ := by push_cast; ring
  · change |j+(m:ℤ)*t.2| ≤ _
    calc
      _ ≤ |j|+(m:ℤ)*|t.2| := by simpa [abs_mul] using abs_add_le j ((m:ℤ)*t.2)
      _ ≤ (m:ℤ)+(m:ℤ)*R := by
        apply add_le_add _ (mul_le_mul_of_nonneg_left hy (by positivity))
        dsimp [j]; rw [abs_of_nonneg (by positivity)]
        exact_mod_cast (ZMod.val_lt b).le
      _ = _ := by push_cast; ring

/-- At each slope, either a vector below the prescribed height marks an exceptional
prime, or explicit representatives of radius 2⌊p/K⌋ exist. The witness has nonzero
second coordinate modulo p, so it uniquely determines the slope. -/
theorem short_or_cover {p K : ℕ} [Fact p.Prime] (r : ZMod p) (hK : 0<K) :
    (∃ u v : ℤ, IsCoprime u v ∧ max u.natAbs v.natAbs<K ∧
       (u:ZMod p)=r*v ∧ (v:ZMod p)≠0) ∨
    (∀ s : ZMod p, ∃ t : ℤ × ℤ, residue r t=s ∧
       |t.1|≤(2*(p/K):ℕ) ∧ |t.2|≤(2*(p/K):ℕ)) := by
  obtain ⟨u,v,cop,hpos,hsqrt,hr⟩ := primitive_short_vector r
  let H := max u.natAbs v.natAbs
  by_cases h : H<K
  · exact Or.inl ⟨u,v,cop,h,hr,short_vector_y_unit r cop hr⟩
  right
  have hs : H*H≤p := (Nat.mul_le_mul hsqrt hsqrt).trans (Nat.sqrt_le p)
  have hd : H≤p/H := (Nat.le_div_iff_mul_le hpos).mpr hs
  have ratios : p/H ≤ p/K := Nat.div_le_div_left (Nat.le_of_not_gt h) hK
  have lim : (H+p/H:ℕ)≤2*(p/K) := by omega
  intro s
  obtain ⟨t,hres,hx,hy⟩ := reps_of_vector r cop hr hpos s
  have lz : ((H+p/H:ℕ):ℤ)≤(2*(p/K):ℕ) := by exact_mod_cast lim
  exact ⟨t,hres,hx.trans lz,hy.trans lz⟩

/-- Sharper control from a certificate at any chosen radius, without requiring that
the root be Fermat, cubic, or even a root of a form. -/
theorem progression_count_of_reps {p R m : ℕ} [Fact p.Prime] [NeZero m]
    (r : ZMod p) (hm : (m:ZMod p)≠0)
    (rep : ∀ s : ZMod p, ∃ t : ℤ × ℤ, residue r t=s ∧ |t.1|≤(R:ℤ) ∧ |t.2|≤(R:ℤ))
    (u v : ZMod m) (s : ZMod p) (x y : ℤ) (W : ℕ) :
    let N := ((grid x y W).filter fun z => progressionMap m r z=((u,v),s)).card
    (W-2*(m*(R+1)))^2 ≤ (m^2*p)*N ∧ (m^2*p)*N ≤ (W+2*(m*(R+1)))^2 := by
  choose f hf hx hy using progression_reps (m:=m) r hm rep
  simpa only [Fintype.card_prod,ZMod.card,pow_two] using
    coset_count_sandwich (progressionMap m r) ((u,v),s) f hf hx hy x y W

/-- Exact square sandwich for arbitrary scalar progressions in the original
coordinate square. The main term is W²/(p m²). -/
theorem progression_count {a b c d : ℤ} (ha : a≠0) (irr : Irreducible (polynomial a b c d))
    {p : ℕ} [Fact p.Prime] (r : ZMod p) (root : (a:ZMod p)*r^3+b*r^2+c*r+d=0) :
    ∃ R : ℕ, R^3 ≤ 8*(a.natAbs+b.natAbs+c.natAbs+d.natAbs)*p^2 ∧
      ∀ (m : ℕ) [NeZero m] (_ : (m:ZMod p)≠0) (u v : ZMod m) (s : ZMod p)
        (x y : ℤ) (W : ℕ),
        let N := ((grid x y W).filter fun z => progressionMap m r z=((u,v),s)).card
        (W-2*(m*(R+1)))^2 ≤ (m^2*p)*N ∧ (m^2*p)*N ≤ (W+2*(m*(R+1)))^2 := by
  obtain ⟨R,hR,rep⟩ := bounded_reps ha irr r root
  refine ⟨R,hR,?_⟩
  intro m inst hm u v s x y W
  exact progression_count_of_reps r hm rep u v s x y W

/-- Exact discrepancy for a union of congruence classes, as required by a sieve
whose number of admissible classes depends on its modulus. -/
theorem progression_union_count {p R m : ℕ} [Fact p.Prime] [NeZero m]
    (r : ZMod p) (hm : (m:ZMod p)≠0)
    (rep : ∀ s : ZMod p, ∃ t : ℤ × ℤ, residue r t=s ∧ |t.1|≤(R:ℤ) ∧ |t.2|≤(R:ℤ))
    (S : Finset (ZMod m × ZMod m)) (s : ZMod p) (x y : ℤ) (W : ℕ) :
    let N := ((grid x y W).filter fun z =>
      progressionMap m r z ∈ S ×ˢ {s}).card
    S.card*(W-2*(m*(R+1)))^2 ≤ (m^2*p)*N ∧
    (m^2*p)*N ≤ S.card*(W+2*(m*(R+1)))^2 := by
  classical
  let T := S ×ˢ {s}
  let N (b : (ZMod m × ZMod m) × ZMod p) :=
    ((grid x y W).filter fun z => progressionMap m r z=b).card
  have sides (b) (hb : b∈T) :
      (W-2*(m*(R+1)))^2 ≤ m^2*p*N b ∧ m^2*p*N b ≤ (W+2*(m*(R+1)))^2 := by
    rcases b with ⟨⟨u,v⟩,s'⟩
    have eqn : s' = s := mem_singleton.mp (mem_product.mp hb).2
    subst s'
    exact progression_count_of_reps r hm rep u v s x y W
  have hl := sum_le_sum (fun b hb => (sides b hb).1)
  have hu := sum_le_sum (fun b hb => (sides b hb).2)
  have eqn : ∑ b ∈ T, N b = ((grid x y W).filter fun z => progressionMap m r z ∈ T).card :=
    sum_card_fiberwise_eq_card_filter (grid x y W) T (progressionMap m r)
  rw [←mul_sum,eqn] at hl hu
  simpa [T] using And.intro hl hu

end ThreeCubesResearch.SquarefreeCubicSlopeLattices
#print axioms ThreeCubesResearch.SquarefreeCubicSlopeLattices.count_sandwich

#print axioms ThreeCubesResearch.SquarefreeCubicSlopeLattices.slope_count
#print axioms ThreeCubesResearch.SquarefreeCubicSlopeLattices.affine_fiber

#print axioms ThreeCubesResearch.SquarefreeCubicSlopeLattices.gcd_layer_count
#print axioms ThreeCubesResearch.SquarefreeCubicSlopeLattices.gcd_layer_cutoff

#print axioms ThreeCubesResearch.SquarefreeCubicSlopeLattices.gcd_tail_count

#print axioms ThreeCubesResearch.SquarefreeCubicSlopeLattices.progression_count

#print axioms ThreeCubesResearch.SquarefreeCubicSlopeLattices.short_or_cover

#print axioms ThreeCubesResearch.SquarefreeCubicSlopeLattices.progression_union_count
