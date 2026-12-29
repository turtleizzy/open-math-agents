import Dec29FXMeshClean

/-! Rational approximations from a common point or a common plane. -/
namespace ThreeCubesResearch.MeshSharp
open Stride MeshContact Finset

variable {T : ℕ → Vec} {n C W d : ℤ} {L : Equations} {S G : Finset ℕ}
  {N U v w X A : Vec} {p m M t : ℕ}

theorem scale_le (a : d ≠ 0) (x : ℤ) : |x| ≤ |d*x| := by
  rw [abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (abs_one a)

theorem height_mono {x y : ℕ} (tp : 2 ≤ t) (le : x ≤ y) :
    (t:ℤ)^x ≤ (t:ℤ)^y :=
  pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ t by omega)) le

theorem height_lt {x y : ℕ} (tp : 2 ≤ t) (lt : x < y) :
    (t:ℤ)^x < (t:ℤ)^y :=
  pow_lt_pow_right₀ (by exact_mod_cast (show 1 < t by omega)) lt

theorem height_prod {x y : ℕ} {a b : ℤ}
    (ha : |a| ≤ (t:ℤ)^x) (hb : |b| ≤ (t:ℤ)^y) :
    |a*b| ≤ (t:ℤ)^(x+y) := by
  rw [abs_mul,pow_add]
  exact mul_le_mul ha hb (abs_nonneg _) (by positivity)

theorem height_square {x : ℕ} {a : ℤ} (h : |a| ≤ (t:ℤ)^x) :
    |a^2| ≤ (t:ℤ)^(2*x) := by
  rw [abs_pow, mul_comm 2 x, pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

theorem weight_one {a : ℤ} {x : ℕ} (e : a ≤ t) :
    a*(t:ℤ)^x ≤ (t:ℤ)^(x+1) := by
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right e (by positivity)

theorem Low.squared (tp : 2 ≤ t) (d0 : d ≠ 0)
    (dd : |d| ≤ (t:ℤ)^1250) (aa : ∀ i, |A i| ≤ (t:ℤ)^1250) :
    Low (ratio (Square A) (d^2)) t :=
  ⟨_,_,pow_ne_zero 2 d0,(height_square dd).trans (height_mono tp (by decide)),
    fun i => (height_square (aa i)).trans (height_mono tp (by decide)),rfl⟩

theorem Common.point (c : Common T n t S L) (f : Family n C T)
    (ps : PrimeSet S n M) (tp : 2 ≤ t) (r : Slice T n t G L)
    (same : allNormals L) : Winner T S t := by
  have bound : |(1:ℤ)| ≤ (t:ℤ)^1250 := by
    rw [_root_.abs_one]
    exact one_le_pow₀ (by omega)
  apply c.finish (Low.squared (A := r.base) tp (by decide) bound
    (fun i => (r.size i).trans (height_mono tp (by decide))))
  intro F hf u
  obtain ⟨p,hp,⟨a⟩⟩ := u.piece tp (c.tiny _ hf) (by decide : (1:ℤ)≠0)
    (show |(1:ℤ)| ≤ (t:ℤ)^0 by simp) (by decide : 3*51+0 < 233)
  have pr := (ps p (c.contained _ hf hp)).1
  refine ⟨p,hp,Approx.raw f pr
    ((Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 18 ≤ 51)).trans a.large)
    (a.power.trans u.div) u.qp ?_ ?_⟩
  · simpa using (Nat.prime_iff_prime_int.mp pr).not_dvd_one
  · have eq : u.base = r.base := r.toModel.singleton u.toModel same
    intro i
    simp [Square,← eq,u.point]

theorem primitive_normal (pr : proper L) :
    ∃ (N U : Vec) (W : ℤ), dot U N = 1 ∧
      ∀ t : Model L, dot t.base N = W ∧ ∀ v ∈ t.rows, dot v N = 0 := by
  obtain ⟨a,⟨k,hk⟩,na⟩ := pr
  obtain ⟨d,N,U,dp,rfl,un⟩ := primitive na
  by_cases ex : Nonempty (Model L)
  · obtain ⟨s⟩ := ex
    refine ⟨N,U,dot s.base N,un,?_⟩
    intro t
    obtain ⟨et,rt⟩ := (t.iff_mem _ _).mp hk
    have es := ((s.iff_mem _ _).mp hk).1
    constructor
    · rw [dot_scale] at et es
      exact mul_left_cancel₀ dp.ne' (et.trans es.symm)
    · intro v hv
      have h := rt v hv
      rw [dot_scale] at h
      exact (mul_eq_zero.mp h).resolve_left dp.ne'
  · exact ⟨N,U,0,un, fun t => (ex ⟨t⟩).elim⟩

theorem Slice.plane_step (u : Slice T n t S L) (tp : 2 ≤ t)
    (un : dot U N = 1) (pl : dot u.base N = W ∧ ∀ v ∈ u.rows, dot v N = 0)
    (pair : ∃ v ∈ u.rows, ∃ w ∈ u.rows, cross v w ≠ 0) :
    (∀ i, |N i| ≤ (t:ℤ)^157) ∧ ∃ d : ℤ, d ≠ 0 ∧ |d| ≤ (t:ℤ)^157 ∧
      ∀ i, (u.m:ℤ) ∣ d*(n*N i-W*u.base i^2) := by
  obtain ⟨v,hv,w,hw,ne⟩ := pair
  let d := dot U (cross v w)
  have e : cross v w = d • N := cross_normal un (pl.2 _ hv) (pl.2 _ hw)
  have dn : d ≠ 0 := by
    intro h
    exact ne (by rw [e,h,zero_smul])
  have c (i) : |d*N i| ≤ (t:ℤ)^157 := by
    have h := cross_bound (u.width _ hv) (u.width _ hw) i
    rw [e,Pi.smul_apply,smul_eq_mul,← pow_mul] at h
    exact h.trans (weight_one (by exact_mod_cast tp))
  refine ⟨fun i => (scale_le dn (N i)).trans (c i),d,dn,?_,?_⟩
  · obtain ⟨i,h⟩ := exists_coord (dot_ne un)
    exact (scale_le h d).trans (by rw [mul_comm]; exact c i)
  · intro i
    have h : (u.m:ℤ) ∣ cube u.base*cross v w i -
        dot u.base (cross v w)*u.base i^2 := by
      rw [minor_polar]
      exact dvd_add (dvd_mul_of_dvd_right (u.tan _ hv) _)
        (dvd_mul_of_dvd_right (u.tan _ hw) _)
    rw [e,Pi.smul_apply,smul_eq_mul,dot_scale,pl.1] at h
    convert dvd_sub h (dvd_mul_of_dvd_right u.level (d*N i)) using 1 <;> try rfl
    ring

theorem plane_unit (hp : p.Prime) (good : ¬(p:ℤ) ∣ 3*n)
    (un : dot U N = 1) (a : ∀ i, (p:ℤ) ∣ n*N i-W*X i^2) :
    ¬(p:ℤ) ∣ W := by
  intro bad
  have pr := Nat.prime_iff_prime_int.mp hp
  have div (i) : (p:ℤ) ∣ N i := by
    have u := (dvd_sub_left (dvd_mul_of_dvd_left bad _)).mp (a i)
    exact (pr.dvd_or_dvd u).resolve_left fun h => good (dvd_mul_of_dvd_right h _)
  apply pr.not_dvd_one
  rw [←un]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right (div 0) _)
    (dvd_mul_of_dvd_right (div 1) _)) (dvd_mul_of_dvd_right (div 2) _)

theorem Slice.plane_site (u : Slice T n t S L) (f : Family n C T)
    (ps : PrimeSet S n M) (tp : 2 ≤ t) (len : S.card ≤ 3)
    (un : dot U N = 1) (pl : dot u.base N = W ∧ ∀ v ∈ u.rows, dot v N = 0)
    (pair : ∃ v ∈ u.rows, ∃ w ∈ u.rows, cross v w ≠ 0) :
    ∃ p ∈ S, ¬ (p:ℤ) ∣ W ∧ Approx T (ratio (n • N) W) p t := by
  obtain ⟨d,dn,db,h⟩ := (u.plane_step tp un pl pair).2
  obtain ⟨p,hp,⟨a⟩⟩ := u.piece tp len dn db (by decide : 3*25+157 < 233)
  have pr := (ps p hp).1
  have raw (i) : (p:ℤ)^a.k ∣ n*N i-W*u.base i^2 := a.cancel _ (h i)
  have nz : a.k ≠ 0 := by
    intro eq
    have large := a.large
    rw [eq,pow_zero] at large
    exact (one_lt_pow₀ (by omega : 1 < t) (by decide : (25:ℕ) ≠ 0)).not_ge large
  have unit := plane_unit pr (ps p hp).2.2 un (X := u.base)
    fun i => (dvd_pow_self _ nz).trans (raw i)
  refine ⟨p,hp,unit,Approx.raw f pr
    ((Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 18 ≤ 25)).trans a.large)
    (a.power.trans u.div) u.qp unit ?_⟩
  rw [←u.point]
  exact raw

theorem Common.plane (c : Common T n t S L) (f : Family n C T)
    (ps : PrimeSet S n M) (ht : 100 ≤ t) (nt : |n| ≤ t) (r : Slice T n t G L)
    (mem : G ∈ c.sets) (pr : proper L)
    (pair : ∃ v ∈ r.rows, ∃ w ∈ r.rows, cross v w ≠ 0) :
    Winner T S t := by
  obtain ⟨N,U,W,un,all⟩ := primitive_normal pr
  have tp : 2 ≤ t := by omega
  have nb := (r.plane_step tp un (all r.toModel) pair).1
  have bd : |W| ≤ (t:ℤ)^2574 := by
    rw [←(all r.toModel).1]
    apply (dot_bound r.size nb).trans
    rw [mul_assoc,←pow_add]
    exact (weight_one (by omega : (3:ℤ) ≤ t)).trans (height_mono tp (by decide))
  obtain ⟨_,_,unit,_⟩ := r.plane_site f (ps.subset (c.contained _ mem)) tp
    (c.tiny _ mem) un (all r.toModel) pair
  have low : Low (ratio (n • N) W) t := by
    refine ⟨W,_,fun h => unit (h.symm ▸ dvd_zero _),bd,?_,rfl⟩
    intro i
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    apply (mul_le_mul nt (nb i) (abs_nonneg _) (by positivity)).trans
    rw [←pow_succ']
    exact height_mono tp (by decide)
  apply c.finish low
  intro F hf u
  have ind := r.toModel.full_transfer u.toModel pair
  obtain ⟨p,hp,_,ok⟩ := u.plane_site f (ps.subset (c.contained _ hf)) tp
    (c.tiny _ hf) un (all u.toModel) ind
  exact ⟨p,hp,ok⟩

#print axioms Common.point
#print axioms Slice.plane_site
#print axioms Common.plane

end ThreeCubesResearch.MeshSharp
